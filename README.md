# Absynth: Synthesis of Abstractions of Basic Action Theories

**Absynth** implements the method of *Incremental Generation of Action Theory
Abstractions* (AAAI 2027). It helps a knowledge engineer build an abstract
(high-level) basic action theory from a concrete (low-level) one, one step at a
time. At each step it

1. synthesizes the axioms of the high-level theory by regression,
2. discharges the side conditions of the corresponding theorem with the SMT
   solver Z3, and
3. reports a diagnostic, with a countermodel when there is one, if the step
   cannot yield a sound abstraction.

Soundness and completeness compose along a chain of steps, so each step can be
checked on its own. You write the low-level theory and the steps in YAML, or call
the operations from Python. Absynth is built on
[sitkit](https://github.com/matteomancanelli/sitkit).

## Contents

- [Installation](#installation)
- [Usage](#usage)
- [Writing a chain](#writing-a-chain)
- [Using it as a library](#using-it-as-a-library)
- [Package layout](#package-layout)
- [Correspondence with the paper](#correspondence-with-the-paper)
- [Limitations](#limitations)
- [Reproducing the paper](#reproducing-the-paper)
- [Tests and benchmarks](#tests-and-benchmarks)
- [Citing](#citing)
- [Licence](#licence)

## Installation

Absynth needs Python 3.10 or later. Its dependencies are
[sitkit](https://github.com/matteomancanelli/sitkit) (pinned to `v0.1.0`),
[`z3-solver`](https://pypi.org/project/z3-solver/) (≥ 4.13) and
[`pyyaml`](https://pypi.org/project/PyYAML/) (≥ 6.0); `pytest` is needed only for
the tests. It has been tested with Python 3.10 (z3-solver 4.13.0, PyYAML 6.0) and
Python 3.12 (z3-solver 5.5.0, PyYAML 6.0.4).

With pip, from GitHub (this also installs the pinned sitkit):

```bash
pip install "git+https://github.com/matteomancanelli/absynth.git@v0.1.0"
```

From a clone, with the test dependencies:

```bash
git clone https://github.com/matteomancanelli/absynth.git
cd absynth
pip install -e ".[dev]"
pytest
```

With conda, from a clone: `conda env create -f environment.yml`, then
`conda activate absynth`.

To develop against a local clone of sitkit instead of the pinned version:

```bash
pip install -e "../sitkit[dev]"
pip install --no-deps -e .
```

(`--no-deps` is needed because pip always fetches a dependency pinned to a Git
URL, even when sitkit is already installed.)

## Usage

```bash
absynth show <theory.yaml>                # load, validate and print a BAT
absynth run  <chain.yaml>                 # run an abstraction chain

absynth run  <chain.yaml> --verbose       # print the full theory after each step
absynth run  <chain.yaml> --simplify      # simplify conditions modulo the background theory
absynth run  <chain.yaml> --out D_h.yaml  # write the final HL theory as YAML
```

The bundled examples:

```bash
absynth show examples/yaml/door.yaml
absynth run  examples/yaml/door_chain.yaml     # DPabs -> AddHLfluents -> DropLLfluents
absynth run  examples/yaml/travel_chain.yaml   # D^{ta01} -> D^{ta02} -> D^{ta03}
absynth run  examples/yaml/nondet_chain.yaml   # a nondeterministic mapped program
absynth run  examples/yaml/handle_chain.yaml   # state abstraction, then SuppressParams
```

`--simplify` is an optional post-pass. Synthesized conditions are correct but can
be much more verbose than necessary; the pass rewrites each into an equivalent,
simpler form modulo the background theory (state constraints and mapping axioms).
Every rewrite is checked for equivalence, so the result is always equivalent to
the input. Its cost grows with the theory, which is why it is opt-in.

`--out` writes the high-level theory in the same format you write by hand, so it
can be inspected, kept, or used as the base theory of a further chain.

Theories are written in sitkit's YAML format: see
[Writing a theory](https://github.com/matteomancanelli/sitkit#writing-a-theory).

## Writing a chain

A chain file names a base theory and a list of steps. Each step's mapping is
parsed against the theory *as it stands at that point*; the operation runs, the
result is validated and reported, and it becomes the input of the next step.

```yaml
theory: door.yaml            # path relative to this file, or an inline theory

steps:
  - op: dpabs                # abstraction of deterministic programs
    name: door_h1
    mapping:
      actions:
        "enter(x)": "unlock(x); push(x)"
    new_actions: [enter]
    dropped_actions: [unlock, push]

  - op: add_hl_fluents       # introduce high-level fluents
    name: door_h2
    mapping:
      fluents:
        "Accessible(x)": "Open(x)"
    new_fluents: [Accessible]

  - op: drop_ll_fluents      # drop low-level fluents now summarized
    name: door_h3
    mapping:
      fluents:
        "Accessible(x)": "Open(x)"
    dropped_fluents: [Open]
    check_complete: true     # also report whether the drop is complete
```

The five operations:

| `op` | What it does | Step keys |
| --- | --- | --- |
| `dpabs` | introduces high-level actions, each mapped to a **deterministic** Golog program | `mapping.actions`, `new_actions`, `dropped_actions` |
| `add_hl_fluents` | introduces high-level fluents, each defined by a low-level formula | `mapping.fluents`, `new_fluents` |
| `drop_ll_fluents` | drops low-level fluents; checks the conditions for soundness (Thm 6), after a one-step Markovianity check that gives a countermodel on failure | `mapping.fluents`, `dropped_fluents`, `check_complete` |
| `ndpabs` | as `dpabs`, for a **nondeterministic** mapped program: it is determinized first, which introduces resolution parameters | `mapping.actions`, `new_actions`, `dropped_actions` |
| `suppress_params` | removes an `ndpabs` action's resolution parameters, once they are shown not to affect any high-level fluent | `action` |

Mapping programs are iteration-free: sequence `δ1; δ2`, test `φ?`, branch
`δ1 | δ2`, choice of argument `pi x. δ`, `nil`, and `if φ then δ1 else δ2 endif`.

**When a step cannot be sound**, it is rejected with a diagnostic instead of
returning a wrong theory:

- a drop that fails the one-step Markovianity check reports a **countermodel**:
  two low-level states that the proposed abstraction cannot tell apart but that
  the low-level theory distinguishes after some action. The check is a
  conservative diagnostic, not a premise of Thm 6: it considers every state that
  satisfies the state constraints and mapping axioms, reachable or not, so with
  weak state constraints it can reject a step that would be sound;
- a fluent that cannot be eliminated reports the offending axiom;
- a `suppress_params` step whose resolution parameters are visible at the high
  level reports two parameter bindings that witness it.

These chains are rejected on purpose (`absynth run` exits with status 1):

```bash
absynth run examples/yaml/nonmarkov_chain.yaml        # drops a fluent needed to predict an effect
absynth run examples/yaml/travel_nondet_chain.yaml    # suppresses parameters that affect room availability
absynth run examples/yaml/handle_chain_rejected.yaml  # suppresses a choice that HandleUsed records
```

`examples/drop_ll_fluents.py` and `examples/nondet.py` show the same kinds of
failure from Python.

## Using it as a library

```python
from sitkit.io.loader import load_theory, load_mapping
from sitkit.io.printing import pp_bat
from absynth.dpabs import dpabs

theory = load_theory("examples/yaml/door.yaml")
mapping = load_mapping({"actions": {"enter(x)": "unlock(x); push(x)"}}, theory)
hl = dpabs(theory, mapping, new_actions=["enter"], dropped_actions=["unlock", "push"],
           simplify_conditions=True)
print(pp_bat(hl))
```

The runnable demos build everything in code:

```bash
python examples/dpabs.py            # abstraction of deterministic programs
python examples/add_hl_fluents.py   # introducing high-level fluents
python examples/drop_ll_fluents.py  # dropping fluents, including a failed Markovianity check
python examples/functional.py       # functional fluents and arithmetic
python examples/nondet.py           # nondeterministic mapped programs
python examples/mapping.py          # building, applying and composing mappings
python examples/verify.py           # the SMT layer of sitkit directly
```

## Package layout

```
absynth/
  dpabs.py              DPabs: for each new HL action, the precondition R[True, δ]
                        and the effect conditions by regression through δ; assembles
                        the HL theory and derives its successor state axioms
  add_hl_fluents.py     AddHLfluents: effect axioms for each new HL fluent and action,
                        initial axioms F(x, S0) <-> m(F(x))[S0]
  drop_ll_fluents.py    DropLLfluents: one-step Markovianity check over two SMT
                        snapshots (a diagnostic); elimination of dropped fluents
                        (replacing m(F(x)) by F(x), with Boolean and integer
                        forgetting as fallbacks), each rewrite checked equivalent
                        modulo Phi_m, Phi_sc and D_coa; assembly; completeness
                        check m(D^h_S0) |= D^l_S0
  nondet.py             parameter independence (PIndep) of a determinized action,
                        with a countermodel on failure; SuppressParams
  simplify_pass.py      optional post-pass: simplify every condition of a theory
                        modulo the background theory
  cli.py                the `absynth` command (show, run)
examples/               runnable demos; examples/yaml/ holds theories and chains
repro/                  scripts that reproduce the evaluation of the paper
bench/                  SMT-cost measurements of the simplification pass
tests/                  pytest suite
```

## Correspondence with the paper

The paper's sections are unnumbered; theorem numbers refer to the camera-ready
version of the AAAI 2027 paper.

| Paper | Code |
| --- | --- |
| Transitivity of sound/complete abstraction (Thm 1–2, Cor 3) | chains of steps; `sitkit.abstraction.mapping.compose` |
| Abstraction of deterministic programs (Thm 4) | `absynth.dpabs` |
| State/predicate abstraction: adding fluents (Thm 5) | `absynth.add_hl_fluents` |
| State/predicate abstraction: dropping fluents (Thm 6, conditions modulo Φ_m ∪ Φ_sc ∪ D_coa) | `absynth.drop_ll_fluents` |
| Markovian mapping (definition, after Luo et al. 2020): one-step check with countermodel | `absynth.drop_ll_fluents.markovian_countermodel` |
| Abstraction of nondeterministic programs: Determinize (Alg 1, Thm 8) | `sitkit.golog.determinize` |
| PIndep and SuppressParams (Thm 9); SameHLState (Thm 7) | `absynth.nondet` |
| Validation by SMT reasoning (Implementation) | `sitkit.smt` |
| The accommodation example (appendix) | `examples/yaml/travel*.yaml`, `examples/functional.py`, `examples/nondet.py` |

## Limitations

- **The accommodation example stops at `D^{ta05}`.** It correctly fails the
  parameter-independence check, because the room-level effects depend on the
  picked room. Completing it to `D^{ta06}` needs a counting construct (`#r.φ`),
  which is not implemented, and a stronger elimination of dropped fluents. The
  passing SuppressParams path is shown by the smaller `open` example.
- **Elimination is syntactic.** After determinization, simplification can leave
  `¬F1 ∧ ¬F2` where a summary is mapped to `F1 ∨ F2`; the matcher and the
  forgetting fallbacks do not eliminate that occurrence.
- **No iteration** in mapped programs: it would need fixpoint reasoning.
- **SMT cost.** The simplification pass re-encodes the background theory for
  every check; integer quantifier elimination can be expensive.

## Reproducing the paper

The evaluation in the section *Implementation* of the paper is reproduced by
the scripts in [`repro/`](repro/README.md), run from the root of the repository:

```bash
python -m repro.run_all     # Table 1, the 56 checks, diagnostics, scalability
```

[`repro/README.md`](repro/README.md) maps each claim of the paper to a script and
an output file, and says what each measurement includes.

## Tests and benchmarks

```bash
pytest                      # 113 tests
python -m bench.scaling     # SMT cost of the simplification pass (about 1 min)
```

Run the benchmarks in a fresh process, not inside pytest: Z3's shared global
context skews the timings. See [bench/README.md](bench/README.md).

## Citing

If you use Absynth, please cite:

> Bita Banihashemi, Yves Lespérance, Yongmei Liu, Matteo Mancanelli.
> *Incremental Generation of Action Theory Abstractions.* AAAI 2027.

```bibtex
@inproceedings{banihashemi2027incremental,
  author    = {Banihashemi, Bita and Lesp{\'e}rance, Yves and Liu, Yongmei and Mancanelli, Matteo},
  title     = {Incremental Generation of Action Theory Abstractions},
  booktitle = {Proceedings of the AAAI Conference on Artificial Intelligence},
  year      = {2027}
}
```

## Licence

MIT, see [LICENSE](LICENSE).
