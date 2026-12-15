# Reproducing the evaluation of the paper

These scripts reproduce every result in the section *Implementation* of
*Incremental Generation of Action Theory Abstractions* (AAAI 2027). Run them
from the root of the repository, after installing Absynth (see the main
[README](../README.md#installation)):

```bash
python -m repro.run_all            # everything, about 5 minutes
python -m repro.run_all --quick    # a smoke test: no timing, small sizes
```

Each script can also be run on its own (`python -m repro.table1`, and so on);
`--help` lists the options. Results go to `repro/results/<date>/`, or to the
folder given with `--out`.

## What is measured

Every timed run happens in a fresh Python process, because Z3 keeps a global
context that would otherwise carry over from one run to the next. A time covers
the steps of a chain only: for each step, parsing its mapping, the operation with
its SMT checks, the reports that `absynth run` prints (the one-step Markovianity
check, parameter independence, completeness when asked) and the validation of
the result. It does not include starting Python, importing the packages, or
loading the chain file and the base theory. Times are medians of 5 runs.

*Checks* are calls to `z3.Solver.check()`, counted in a separate process with
`bench/smt_counter.py`.

*Nodes* are the size of the output theory, `sitkit.sitcalc.metrics.bat_size`:
the number of nodes of the syntax tree of the axioms of the basic action theory
(initial axioms, state constraints, precondition axioms and successor state
axioms), each written in full with its left-hand side. Every connective,
quantifier, bound variable, atom and term counts 1. Effect axioms are not part
of the theory and are not counted; `table1.json` gives their size in the
breakdown by component.

## Correspondence with the paper

| Paper (section *Implementation*) | Script | Output |
| --- | --- | --- |
| Three chains: input sizes (actions, fluents), number of steps; "All eight steps were successfully completed and yielded syntactically valid BATs" | `repro.table1` | `table1.json`, `table1.csv` |
| Table 1: time, checks and nodes, without and with simplification; "simplification shrinks the output theories by 12–45%" | `repro.table1` | `table1.json`, `table1.csv` |
| The single-door case: "All 56 checks across two simplification configurations passed" | `repro.door_checks` | `door_checks.json`, `door_checks.csv` |
| "Two deliberately flawed proposals were rejected with countermodels" | `repro.diagnostics` (`nonmarkov_chain.yaml`, `travel_nondet_chain.yaml`) | `diagnostics.json`, `diagnostics/*.txt` |
| The door variant with `HandleUsed`: suppression fails, then succeeds after state abstraction | `repro.diagnostics` (`handle_chain_rejected.yaml`, `handle_chain.yaml`) | `diagnostics.json`, `diagnostics/*.txt` |
| *Scalability*: 32 and 64 independent copies of the door module, 32 interdependent copies, k conditional blocks with a 15 s limit | `repro.scalability` | `scalability.json`, `scalability.csv` |
| Hardware and software | every script | `environment.json` |

`run_all` also writes `summary.md`, with each number next to the value in the
paper.

### The three chains

| Paper | Chain |
| --- | --- |
| Sequential door | `examples/yaml/door_chain.yaml` |
| Alternative door | `examples/yaml/nondet_chain.yaml` |
| Travel | `examples/yaml/travel_chain.yaml` |

### The single-door checks

For the door `door1` and every assignment of the fluents in the initial state, the
chain is run and, on the final theory, the script checks whether the high-level
action is executable in `S0` and, if it is, the value of each high-level fluent
afterwards. Each value is compared with an expectation written by hand in
`door_checks.py`. Sequential door: 8 assignments of `HasKey`, `Unlocked`, `Open`;
`enter` is executable in 4, and then `HasKey`, `Unlocked`, `Accessible` are
checked: 8 + 4 × 3 = 20 checks. Alternative door: 4 assignments of `Broken`,
`Open`; `open` is executable in 2, and then `Broken`, `Open` are checked:
4 + 2 × 2 = 8. That is 28 per configuration, 56 in all. The script also compares
each expectation with the low-level theory, through the mapped program; this
cross-check is reported separately.

### Scalability

- **Copies.** `door.yaml` copied N times with distinct symbols per copy, and the
  three steps of `door_chain.yaml` applied to all copies at once; 64 copies have
  128 actions and 192 fluents. In the interdependent variant, `unlock_i(x)` also
  requires `Open_{i-1}(x)`.
- **Regression stress.** The door theory is fixed, and one DPabs step maps a new
  action `go(x)` to k repetitions of
  `if Unlocked(x) then push(x) else unlock(x) endif`. DPabs makes no solver
  calls here, and the output theory has the same size for every k, but regression
  doubles the formula at each conditional, so the time grows exponentially. Each
  run has a 15 s limit; k grows until every run of some k exceeds it.

## The run in the paper

The numbers in the paper come from the run in `results/2026-12-15-wsl/`: an
Intel Core Ultra 7 355 under WSL2, Python 3.12.16 and Z3 5.5.0, with the two
repositories copied into the Linux file system (not under `/mnt/c`), installed
in a fresh virtual environment, and `python -m repro.run_all`. Times depend on
the machine; checks, nodes and the outcome of every check do not.

## Running on Windows

With [uv](https://docs.astral.sh/uv/) and Git for Windows, from PowerShell,
with `sitkit` and `absynth` cloned side by side:

```powershell
cd absynth
uv venv --python 3.12 .venv
.venv\Scripts\activate
uv pip install -e "..\sitkit[dev]"
uv pip install --no-deps -e .
python -m repro.run_all
```

Close other programs and keep the laptop on mains power during the run.

## Notes

- `environment.json` records the machine, the software versions and whether the
  run was under WSL.
- `bench/` holds a separate benchmark of the simplification pass
  (`bench/scaling.py`); none of its numbers is in the paper.
