"""Scalability experiments of the paper's evaluation.

    python -m repro.scalability
    python -m repro.scalability --runs 1 --copies 8 16 32 64 --max-blocks 12

Every measurement runs in a fresh process; times are medians over ``--runs``
processes and cover the chain's steps only (see :func:`repro.common.run_steps`).
None of these runs uses the simplification pass.

1. **Independent copies of the door module.** The door theory of
   ``examples/yaml/door.yaml`` is copied N times with distinct symbols per copy
   (``unlock_i``, ``push_i``, ``HasKey_i``, ``Unlocked_i``, ``Open_i``), so N copies
   have 2N actions and 3N fluents. The chain is that of ``door_chain.yaml``,
   applied to all copies at once: DPabs with ``enter_i(x) = unlock_i(x);
   push_i(x)``, AddHLfluents with ``Accessible_i(x) = Open_i(x)``, and
   DropLLfluents of every ``Open_i``, with the completeness check.
2. **Interdependent copies.** As above, but ``unlock_i(x)`` also requires
   ``Open_{i-1}(x)`` (a door can be unlocked only if the preceding one is open).
3. **Regression stress.** The door theory is fixed and a single DPabs step maps a
   new action ``go(x)`` to k repetitions of the conditional block

       if Unlocked(x) then push(x) else unlock(x) endif

   DPabs regresses through the program to synthesize the precondition and the
   effect conditions; it makes no solver calls (the script checks this). Explicit
   regression doubles the formula at each conditional, so the time grows
   exponentially with k, while the simplified output stays the same size. Each run
   has a limit of ``--limit`` seconds (default 15); k increases until every run of
   some k exceeds the limit, or up to ``--max-blocks``.

Writes ``scalability.json`` and ``scalability.csv`` to the output folder.
"""

from __future__ import annotations

import argparse
from typing import Dict, List, Tuple

from repro.common import (
    EXAMPLES, emit, median, results_dir, run_steps, run_worker, write_csv,
    write_environment, write_json,
)

MODULE = "repro.scalability"
BLOCK = "if Unlocked(x) then push(x) else unlock(x) endif"


# ---------------------------------------------------------------------------
# Constructions
# ---------------------------------------------------------------------------

def door_copies(n: int, interdependent: bool) -> Tuple[dict, List[dict]]:
    """The theory with ``n`` copies of the door module and the 3-step chain."""
    ids = range(1, n + 1)
    actions, fluents, preconditions, effects = [], [], {}, []
    for i in ids:
        actions += [{"name": f"unlock_{i}", "params": ["x"]},
                    {"name": f"push_{i}", "params": ["x"]}]
        fluents += [{"name": f"{f}_{i}", "params": ["x"]}
                    for f in ("HasKey", "Unlocked", "Open")]
        needs_previous = interdependent and i > 1
        preconditions[f"unlock_{i}"] = (
            f"HasKey_{i}(x)" + (f" & Open_{i - 1}(x)" if needs_previous else ""))
        preconditions[f"push_{i}"] = f"Unlocked_{i}(x)"
        effects += [{"action": f"unlock_{i}", "fluent": f"Unlocked_{i}(x)"},
                    {"action": f"push_{i}", "fluent": f"Open_{i}(x)"}]
    theory = {
        "theory": f"doors_{n}{'_dep' if interdependent else ''}",
        "sorts": ["Object"],
        "constants": [{"name": "door1", "sort": "Object"}],
        "actions": actions,
        "fluents": fluents,
        "preconditions": preconditions,
        "effects": effects,
        "initial": [f"HasKey_{i}(door1)" for i in ids],
    }
    summary = {f"Accessible_{i}(x)": f"Open_{i}(x)" for i in ids}
    steps = [
        {"op": "dpabs", "name": "doors_h1",
         "mapping": {"actions": {f"enter_{i}(x)": f"unlock_{i}(x); push_{i}(x)" for i in ids}},
         "new_actions": [f"enter_{i}" for i in ids],
         "dropped_actions": [a["name"] for a in actions]},
        {"op": "add_hl_fluents", "name": "doors_h2",
         "mapping": {"fluents": summary},
         "new_fluents": [f"Accessible_{i}" for i in ids]},
        {"op": "drop_ll_fluents", "name": "doors_h3",
         "mapping": {"fluents": summary},
         "dropped_fluents": [f"Open_{i}" for i in ids],
         "check_complete": True},
    ]
    return theory, steps


def regression_stress(k: int) -> Tuple[str, List[dict]]:
    """The door theory and a DPabs step mapping go(x) to ``k`` conditional blocks."""
    program = "; ".join([BLOCK] * k)
    steps = [{"op": "dpabs", "name": f"door_go_{k}",
              "mapping": {"actions": {"go(x)": program}},
              "new_actions": ["go"], "dropped_actions": []}]
    return str(EXAMPLES / "door.yaml"), steps


# ---------------------------------------------------------------------------
# Worker
# ---------------------------------------------------------------------------

def worker(kind: str, size: int, mode: str) -> None:
    from sitkit.io.loader import load_theory
    from sitkit.sitcalc.metrics import bat_size

    if kind == "blocks":
        spec, steps = regression_stress(size)
    else:
        spec, steps = door_copies(size, interdependent=(kind == "interdependent"))
    theory = load_theory(spec)

    if mode == "time":
        _, _, seconds, _ = run_steps(theory, steps, EXAMPLES, simplify=False)
        emit({"seconds": seconds})
        return

    from bench.smt_counter import Meter
    with Meter(kind) as meter:
        final, reports, _, _ = run_steps(theory, steps, EXAMPLES, simplify=False)
    emit({
        "input_actions": len(theory.actions),
        "input_fluents": len(theory.fluents) + len(theory.functional_fluents),
        "checks": meter.checks,
        "nodes": bat_size(final),
        "steps_valid": sum(r["valid"] for r in reports),
        "steps": len(reports),
    })


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def measure(kind: str, size: int, runs: int, limit: float = None) -> Dict:
    """Counts (one process, no time limit unless ``limit``) and ``runs`` timed
    processes. A timed run over ``limit`` is recorded as ``None``."""
    args = [kind, str(size)]
    slack = 10.0  # interpreter start-up and imports, outside the measured time
    timeout = None if limit is None else limit + slack
    times = []
    for _ in range(runs):
        r = run_worker(MODULE, [*args, "time"], timeout=timeout)
        seconds = None if r is None else r["seconds"]
        if seconds is not None and limit is not None and seconds > limit:
            seconds = None
        times.append(seconds)
    finished = [t for t in times if t is not None]
    counts = (run_worker(MODULE, [*args, "count"], timeout=timeout)
              if finished or limit is None else None)
    return {
        "kind": kind,
        "size": size,
        "times_s": times,
        "time_median_s": round(median(finished), 4) if len(finished) == len(times) else None,
        "runs_over_limit": len(times) - len(finished),
        **(counts or {}),
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--runs", type=int, default=5, help="timed runs per point")
    parser.add_argument("--copies", type=int, nargs="+", default=[32, 64],
                        help="numbers of independent copies")
    parser.add_argument("--interdependent", type=int, nargs="+", default=[32],
                        help="numbers of interdependent copies")
    parser.add_argument("--max-blocks", type=int, default=14,
                        help="largest k for the regression stress test")
    parser.add_argument("--limit", type=float, default=15.0,
                        help="time limit per run of the regression stress test (s)")
    parser.add_argument("--out", help="output folder (default repro/results/<today>)")
    parser.add_argument("--worker", nargs=3, metavar=("KIND", "SIZE", "MODE"),
                        help=argparse.SUPPRESS)
    args = parser.parse_args(argv)

    if args.worker:
        kind, size, mode = args.worker
        worker(kind, int(size), mode)
        return 0

    out = results_dir(args.out)
    write_environment(out)
    rows = []

    def report(row):
        rows.append(row)
        median_s = row["time_median_s"]
        print(f"{row['kind']:<15} {row['size']:>3}  "
              f"actions={row.get('input_actions')} fluents={row.get('input_fluents')}  "
              f"time={median_s if median_s is not None else '>limit'}  "
              f"over limit={row['runs_over_limit']}/{len(row['times_s'])}  "
              f"checks={row.get('checks')}", flush=True)

    for n in args.copies:
        report(measure("independent", n, args.runs))
    for n in args.interdependent:
        report(measure("interdependent", n, args.runs))
    for k in range(1, args.max_blocks + 1):
        row = measure("blocks", k, args.runs, limit=args.limit)
        report(row)
        if row["runs_over_limit"] == len(row["times_s"]):
            break

    write_json(out / "scalability.json", {
        "runs": args.runs, "limit_s": args.limit, "block": BLOCK, "rows": rows})
    write_csv(out / "scalability.csv", [
        {k: (";".join("" if t is None else f"{t:.4f}" for t in v) if k == "times_s" else v)
         for k, v in row.items()} for row in rows])
    print(f"wrote {out / 'scalability.json'} and {out / 'scalability.csv'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
