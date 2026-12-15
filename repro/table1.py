"""Table 1 of the paper: time, solver calls and output size of the three chains,
without and with the simplification pass.

    python -m repro.table1               # 5 timed runs per row
    python -m repro.table1 --runs 1
    python -m repro.table1 --quick       # counts only, no timing (for CI)

Each measurement runs in a fresh process. For each chain and configuration:

* *Time*: median over ``--runs`` processes of the time of the chain's steps, as
  measured by :func:`repro.common.run_steps` (it excludes start-up, imports and
  loading the base theory). No instrumentation is active during timed runs.
* *Checks*: calls to ``z3.Solver.check()`` during the steps, counted in one more
  process with :class:`bench.smt_counter.Meter`, which also counts encodings and
  ``qe`` calls.
* *Nodes*: :func:`sitkit.sitcalc.metrics.bat_size` of the final theory; the
  breakdown by component is saved too.

It also records whether every step completed and returned a valid BAT.

Writes ``table1.json`` and ``table1.csv`` to the output folder.
"""

from __future__ import annotations

import argparse
from pathlib import Path

from repro.common import (
    EXAMPLES, emit, median, results_dir, run_chain_file, run_worker, write_csv,
    write_environment, write_json,
)

MODULE = "repro.table1"

# (label in the paper, chain file)
CHAINS = [
    ("Sequential door", "door_chain.yaml"),
    ("Alternative door", "nondet_chain.yaml"),
    ("Travel", "travel_chain.yaml"),
]

# Values in Table 1 of the paper, for comparison:
# (time in s, checks, nodes), without and with simplification.
PAPER = {
    ("Sequential door", False): (0.019, 5, 64),
    ("Sequential door", True): (0.238, 170, 56),
    ("Alternative door", False): (0.012, 2, 82),
    ("Alternative door", True): (0.080, 94, 45),
    ("Travel", False): (0.065, 3, 486),
    ("Travel", True): (1.982, 927, 372),
}


def worker(chain: str, simplify: bool, mode: str) -> None:
    from sitkit.io.loader import load_theory  # noqa: F401  (import cost outside timing)
    from sitkit.sitcalc.metrics import bat_size_breakdown

    path = EXAMPLES / chain
    if mode == "time":
        _, _, seconds, _ = run_chain_file(path, simplify)
        emit({"seconds": seconds})
        return

    from bench.smt_counter import Meter
    with Meter(chain) as meter:
        final, reports, _, _ = run_chain_file(path, simplify)
    breakdown = bat_size_breakdown(final)
    emit({
        "checks": meter.checks,
        "encodes": meter.encodes,
        "qe": meter.qe,
        "nodes": breakdown["total"],
        "nodes_breakdown": breakdown,
        "steps": reports,
        "final": {"name": final.name, "actions": len(final.actions),
                  "fluents": len(final.fluents) + len(final.functional_fluents)},
    })


def input_size(chain: str):
    from absynth.cli import load_chain
    theory, steps, _ = load_chain(EXAMPLES / chain)
    return {"actions": len(theory.actions),
            "fluents": len(theory.fluents) + len(theory.functional_fluents),
            "steps": len(steps)}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--runs", type=int, default=5, help="timed runs per row")
    parser.add_argument("--quick", action="store_true", help="counts only, no timing")
    parser.add_argument("--out", help="output folder (default repro/results/<today>)")
    parser.add_argument("--worker", nargs=3, metavar=("CHAIN", "SIMPLIFY", "MODE"),
                        help=argparse.SUPPRESS)
    args = parser.parse_args(argv)

    if args.worker:
        chain, simplify, mode = args.worker
        worker(chain, simplify == "1", mode)
        return 0

    out = results_dir(args.out)
    write_environment(out)
    rows, full = [], []
    for label, chain in CHAINS:
        size = input_size(chain)
        for simplify in (False, True):
            counts = run_worker(MODULE, [chain, str(int(simplify)), "count"])
            times = [] if args.quick else [
                run_worker(MODULE, [chain, str(int(simplify)), "time"])["seconds"]
                for _ in range(args.runs)]
            paper = PAPER[(label, simplify)]
            row = {
                "chain": label,
                "file": chain,
                "simplify": simplify,
                "input_actions": size["actions"],
                "input_fluents": size["fluents"],
                "steps": size["steps"],
                "steps_valid": sum(r["valid"] for r in counts["steps"]),
                "time_median_s": round(median(times), 4) if times else None,
                "checks": counts["checks"],
                "nodes": counts["nodes"],
                "encodes": counts["encodes"],
                "qe": counts["qe"],
                "paper_time_s": paper[0],
                "paper_checks": paper[1],
                "paper_nodes": paper[2],
            }
            rows.append(row)
            full.append({**row, "times_s": times, "nodes_breakdown": counts["nodes_breakdown"],
                         "step_reports": counts["steps"], "final": counts["final"]})
            print(f"{label:<17} simplify={str(simplify):<5} "
                  f"time={row['time_median_s']}  checks={row['checks']}  "
                  f"nodes={row['nodes']}  steps valid={row['steps_valid']}/{row['steps']}",
                  flush=True)

    write_json(out / "table1.json", {"runs": 0 if args.quick else args.runs, "rows": full})
    write_csv(out / "table1.csv", rows)
    print(f"wrote {out / 'table1.json'} and {out / 'table1.csv'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
