# bench/ — SMT-cost benchmarks

Standalone measurement harness for the cost of the abstraction operations, in
particular the optional condition-simplification pass (`simplify_conditions=True`).
Not part of the test suite — these are scripts, run in a **fresh process** (running
them mid-`pytest` inflates timings because of Z3 global-context contention across
tests).

## Files

- `smt_counter.py` — non-invasive instrumentation. A `Meter` context manager
  monkeypatches the three cost centers and counts them for a region:
  `z3.Solver.check()` (the atomic SMT call), `Tactic("qe")` invocations, and
  `Z3Encoder.encode()` (re-run on every solver call, so it tracks background size).
- `svgplot.py` — a tiny dependency-free log-log line plotter emitting standalone SVG.
- `scaling.py` — the benchmark: a synthetic sweep + the real travel-chain anchor.
- `scaling_results.csv`, `scaling.svg` — generated outputs (not tracked by git).

## Run

From the repository root:

```
python -m bench.scaling
```

Writes `bench/scaling_results.csv` and `bench/scaling.svg` (about a minute).

## What it shows

The simplification pass visits **every** condition of the assembled theory and
runs each through `Verifier.simplify_modulo`, whose cost is a fixed number of
`Solver.check()` calls proportional to that condition's size.

- **Call count is exactly linear in theory size.** In the synthetic sweep the
  ratio is a dead-constant ~7.4 checks/condition; scaling the theory ×12 scales
  `check()` calls ×12. (On the travel chain the per-condition constant is higher,
  13–18, because its conditions are larger; the linearity in #conditions is the same.)
- **Wall-clock cost grows faster than linearly** (×14 to ×27 across runs for a
  ×12 theory), because every call re-encodes and re-asserts the shared
  background `Φ_sc ∪ Φ_m`, whose size also grows — visible as ~quadratic
  `encode` growth (×69). Batching the checks against a single, once-encoded
  background would remove this redundant work.

Absolute timings depend on the machine and on the Z3 version; the ratios above
come from runs with Z3 5.5 on Python 3.12. The figures reported in the
paper are produced by `repro/`, not by this script.
