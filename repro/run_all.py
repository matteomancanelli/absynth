"""Run every reproduction script and summarize the results against the paper.

    python -m repro.run_all              # the full run (about 5 minutes)
    python -m repro.run_all --quick      # counts only and small sizes (a smoke test)

Each script runs in its own process and writes into the same folder,
``repro/results/<today>`` unless ``--out`` is given. ``summary.md`` then puts
every number next to the value in the paper.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

from repro.common import ROOT, results_dir, write_environment

# Values in the paper (section "Implementation"), for comparison.
PAPER_SCALABILITY = {
    ("independent", 32): "0.72",
    ("independent", 64): "2.50",
    ("interdependent", 32): "1.11",
    ("blocks", 10): "5.93",
    ("blocks", 11): "> 15 (all runs)",
}


def run(module: str, *args: str) -> int:
    print(f"\n$ python -m {module} {' '.join(args)}", flush=True)
    return subprocess.run([sys.executable, "-m", module, *args], cwd=ROOT).returncode


def _load(path: Path):
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else None


def _fmt(value, digits=3):
    if value is None:
        return "–"
    if isinstance(value, float):
        return f"{value:.{digits}f}"
    return str(value)


def summary(out: Path) -> str:
    env = _load(out / "environment.json")
    t1 = _load(out / "table1.json")
    dc = _load(out / "door_checks.json")
    dg = _load(out / "diagnostics.json")
    sc = _load(out / "scalability.json")
    lines = ["# Reproduction of the evaluation (AAAI 2027, section *Implementation*)", ""]

    if env:
        lines += [
            "## Environment", "",
            f"- CPU: {env['cpu']} ({env['logical_cpus']} logical CPUs, "
            f"{env['memory_gib']} GiB)",
            f"- OS: {env['os']}" + (f", under {env['virtualization']}"
                                     if env.get("virtualization") else ""),
            f"- Python {env['python'].split()[0]}, Z3 {env['z3']}",
            f"- sitkit {env['sitkit']['version']} ({env['sitkit'].get('describe', '?')}), "
            f"absynth {env['absynth']['version']} ({env['absynth'].get('describe', '?')})",
            f"- Date: {env['date']}", "",
        ]

    if t1:
        runs = t1["runs"]
        timing = (f"Time: median of {runs} runs, in seconds." if runs
                  else "Time: not measured (`--quick`).")
        lines += [
            "## Table 1", "",
            f"{timing} Paper values in parentheses.", "",
            "| Chain | Time (s) | Checks | Nodes |",
            "| --- | ---: | ---: | ---: |",
        ]
        for r in t1["rows"]:
            name = r["chain"] if not r["simplify"] else "  + simplification"
            lines.append(
                f"| {name} | {_fmt(r['time_median_s'])} ({_fmt(r['paper_time_s'])}) "
                f"| {r['checks']} ({r['paper_checks']}) | {r['nodes']} ({r['paper_nodes']}) |")
        steps = [r for r in t1["rows"] if not r["simplify"]]
        total = sum(r["steps"] for r in steps)
        valid = sum(r["steps_valid"] for r in steps)
        lines += [""]
        lines.append(f"Steps completed with a valid BAT (without simplification): "
                     f"{valid}/{total}; with simplification: "
                     f"{sum(r['steps_valid'] for r in t1['rows'] if r['simplify'])}/{total}.")
        lines.append("")
        reductions = []
        for plain, simp in zip(t1["rows"][0::2], t1["rows"][1::2]):
            red = 100 * (plain["nodes"] - simp["nodes"]) / plain["nodes"]
            reductions.append(red)
            lines.append(f"- {plain['chain']}: inputs {plain['input_actions']} actions, "
                         f"{plain['input_fluents']} fluents, {plain['steps']} steps; "
                         f"simplification reduces the nodes by {red:.0f}%.")
        lines += ["", f"Node reduction: {min(reductions):.0f}–{max(reductions):.0f}% "
                      "(paper: 12–45%).", ""]

    if dc:
        s = dc["summary"]
        lines += [
            "## Single-door checks", "",
            f"{s['passed']}/{s['checks']} checks passed (paper: all 56 passed). "
            f"The cross-check on the low-level theory agrees on "
            f"{s['ll_cross_check_agrees']}/{s['checks']}.", "",
        ]

    if dg:
        lines += ["## Diagnostics", "", "| Command | Exit status | As expected |",
                  "| --- | ---: | --- |"]
        for r in dg:
            lines.append(f"| `{r['command']}` | {r['exit_status']} | "
                         f"{'yes' if r['as_expected'] else 'NO'} |")
        lines.append("")

    if sc:
        lines += [
            "## Scalability", "",
            f"Median of {sc['runs']} runs, in seconds; limit {sc['limit_s']} s per "
            f"run for the regression stress test, whose block is `{sc['block']}`.", "",
            "| Experiment | Size | Actions | Fluents | Time (s) | Runs over limit "
            "| Solver calls | Paper |",
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
        ]
        names = {"independent": "Independent copies", "interdependent":
                 "Interdependent copies", "blocks": "Regression, k blocks"}
        for r in sc["rows"]:
            paper = PAPER_SCALABILITY.get((r["kind"], r["size"]), "")
            lines.append(
                f"| {names[r['kind']]} | {r['size']} | {_fmt(r.get('input_actions'))} "
                f"| {_fmt(r.get('input_fluents'))} | "
                f"{_fmt(r['time_median_s']) if r['time_median_s'] is not None else '> limit'} "
                f"| {r['runs_over_limit']}/{len(r['times_s'])} | {_fmt(r.get('checks'))} "
                f"| {paper} |")
        lines.append("")

    return "\n".join(lines)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", help="output folder (default repro/results/<today>)")
    parser.add_argument("--runs", type=int, default=5, help="timed runs per measurement")
    parser.add_argument("--quick", action="store_true",
                        help="no timing for Table 1, small scalability sizes, 1 run")
    args = parser.parse_args(argv)
    out = results_dir(args.out)
    write_environment(out)
    o = ["--out", str(out)]

    status = 0
    if args.quick:
        status |= run("repro.table1", "--quick", *o)
    else:
        status |= run("repro.table1", "--runs", str(args.runs), *o)
    status |= run("repro.door_checks", *o)
    status |= run("repro.diagnostics", *o)
    if args.quick:
        status |= run("repro.scalability", "--runs", "1", "--copies", "4",
                      "--interdependent", "4", "--max-blocks", "4", *o)
    else:
        status |= run("repro.scalability", "--runs", str(args.runs), *o)

    text = summary(out)
    (out / "summary.md").write_text(text + "\n", encoding="utf-8")
    print(f"\nwrote {out / 'summary.md'}")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
