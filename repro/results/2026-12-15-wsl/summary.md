# Reproduction of the evaluation (AAAI 2027, section *Implementation*)

## Environment

- CPU: Intel(R) Core(TM) Ultra 7 355 (8 logical CPUs, 7.6 GiB)
- OS: Linux-6.18.58.1-microsoft-standard-WSL2-x86_64-with-glibc2.43, under WSL (Windows Subsystem for Linux)
- Python 3.12.16, Z3 5.5.0
- sitkit 0.1.0 (?), absynth 0.1.0 (?)
- Date: 2026-12-15T00:25:36+00:00

## Table 1

Time: median of 5 runs, in seconds. Paper values in parentheses.

| Chain | Time (s) | Checks | Nodes |
| --- | ---: | ---: | ---: |
| Sequential door | 0.019 (0.019) | 5 (5) | 64 (64) |
|   + simplification | 0.238 (0.238) | 170 (170) | 56 (56) |
| Alternative door | 0.012 (0.012) | 2 (2) | 82 (82) |
|   + simplification | 0.080 (0.080) | 94 (94) | 45 (45) |
| Travel | 0.065 (0.065) | 3 (3) | 486 (486) |
|   + simplification | 1.982 (1.982) | 927 (927) | 372 (372) |

Steps completed with a valid BAT (without simplification): 8/8; with simplification: 8/8.

- Sequential door: inputs 2 actions, 3 fluents, 3 steps; simplification reduces the nodes by 12%.
- Alternative door: inputs 2 actions, 2 fluents, 2 steps; simplification reduces the nodes by 45%.
- Travel: inputs 4 actions, 14 fluents, 3 steps; simplification reduces the nodes by 23%.

Node reduction: 12–45% (paper: 12–45%).

## Single-door checks

56/56 checks passed (paper: all 56 passed). The cross-check on the low-level theory agrees on 56/56.

## Diagnostics

| Command | Exit status | As expected |
| --- | ---: | --- |
| `absynth run examples/yaml/nonmarkov_chain.yaml` | 1 | yes |
| `absynth run examples/yaml/travel_nondet_chain.yaml` | 1 | yes |
| `absynth run examples/yaml/handle_chain_rejected.yaml` | 1 | yes |
| `absynth run examples/yaml/handle_chain.yaml` | 0 | yes |

## Scalability

Median of 5 runs, in seconds; limit 15.0 s per run for the regression stress test, whose block is `if Unlocked(x) then push(x) else unlock(x) endif`.

| Experiment | Size | Actions | Fluents | Time (s) | Runs over limit | Solver calls | Paper |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Independent copies | 32 | 64 | 96 | 0.717 | 0/5 | 67 | 0.72 |
| Independent copies | 64 | 128 | 192 | 2.502 | 0/5 | 131 | 2.50 |
| Interdependent copies | 32 | 64 | 96 | 1.107 | 0/5 | 129 | 1.11 |
| Regression, k blocks | 1 | 2 | 3 | 0.001 | 0/5 | 0 |  |
| Regression, k blocks | 2 | 2 | 3 | 0.002 | 0/5 | 0 |  |
| Regression, k blocks | 3 | 2 | 3 | 0.005 | 0/5 | 0 |  |
| Regression, k blocks | 4 | 2 | 3 | 0.015 | 0/5 | 0 |  |
| Regression, k blocks | 5 | 2 | 3 | 0.038 | 0/5 | 0 |  |
| Regression, k blocks | 6 | 2 | 3 | 0.098 | 0/5 | 0 |  |
| Regression, k blocks | 7 | 2 | 3 | 0.249 | 0/5 | 0 |  |
| Regression, k blocks | 8 | 2 | 3 | 0.646 | 0/5 | 0 |  |
| Regression, k blocks | 9 | 2 | 3 | 1.914 | 0/5 | 0 |  |
| Regression, k blocks | 10 | 2 | 3 | 5.934 | 0/5 | 0 | 5.93 |
| Regression, k blocks | 11 | – | – | > limit | 5/5 | – | > 15 (all runs) |

