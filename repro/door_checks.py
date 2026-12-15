"""The single-door checks of the paper's evaluation ("All 56 checks across two
simplification configurations passed").

    python -m repro.door_checks

For one door, ``door1``, and for every assignment of truth values to the fluents
in the initial state, the script builds the low-level theory with that initial
state, runs the chain, and evaluates on the final high-level theory:

* whether the high-level action is executable in ``S0`` (one check), and
* if it is, the value of each high-level fluent after it (one check per fluent).

Each value is compared with an expectation written by hand below. A value is
*true* or *false* if the final theory's initial database (with its state
constraints) entails the formula or its negation, after regression to ``S0``;
otherwise it is *unknown*, which counts as a failure.

* Sequential door (``door_chain.yaml``): 8 assignments to ``HasKey``,
  ``Unlocked``, ``Open``. The final theory has the action ``enter`` and the
  fluents ``HasKey``, ``Unlocked``, ``Accessible``: 8 + 4 x 3 = 20 checks.
* Alternative door (``nondet_chain.yaml``): 4 assignments to ``Broken`` and
  ``Open``. The final theory has the action ``open`` and the fluents ``Broken``,
  ``Open``: 4 + 2 x 2 = 8 checks.

That is 28 checks per configuration, 56 without and with simplification.

As a cross-check, which is not counted among the 56, each expectation is also
compared with the low-level theory, by regressing through the mapped program:
executability is ``R[True, m(A(door1))]`` and a fluent ``F`` after the action is
``R[m(F(door1)), m(A(door1))]``, both evaluated in ``S0``.

Writes ``door_checks.json`` and ``door_checks.csv`` to the output folder.
"""

from __future__ import annotations

import argparse
import itertools
from typing import Dict, List, Optional

import yaml

from repro.common import EXAMPLES, results_dir, run_steps, write_csv, write_environment, write_json

OBJ = "Object"


# ---------------------------------------------------------------------------
# Hand-derived expectations
# ---------------------------------------------------------------------------

def expect_sequential(init: Dict[str, bool]) -> Dict[str, Optional[bool]]:
    """enter(x) = unlock(x); push(x). unlock needs HasKey and makes Unlocked
    true; push needs Unlocked and makes Open (hence Accessible = Open) true.
    So enter is executable iff HasKey holds, and afterwards HasKey is unchanged
    (true), Unlocked and Accessible are true."""
    executable = init["HasKey"]
    after = {"HasKey": init["HasKey"], "Unlocked": True, "Accessible": True}
    return {"executable": executable, **(after if executable else {})}


def expect_alternative(init: Dict[str, bool]) -> Dict[str, Optional[bool]]:
    """open(x) = openLatch(x) | openHandle(x). Both need ~Broken and make Open
    true. So open is executable iff the door is not broken, and afterwards it is
    still not broken and open."""
    executable = not init["Broken"]
    after = {"Broken": init["Broken"], "Open": True}
    return {"executable": executable, **(after if executable else {})}


CASES = [
    # label, theory file, chain file, initial fluents, HL action, HL fluents,
    # expectation, mapping of the whole chain (HL -> LL) for the cross-check
    ("Sequential door", "door.yaml", "door_chain.yaml",
     ["HasKey", "Unlocked", "Open"], "enter", ["HasKey", "Unlocked", "Accessible"],
     expect_sequential,
     {"actions": {"enter(x)": "unlock(x); push(x)"},
      "fluents": {"Accessible(x)": "Open(x)"}}),
    ("Alternative door", "nondet.yaml", "nondet_chain.yaml",
     ["Broken", "Open"], "open", ["Broken", "Open"],
     expect_alternative,
     {"actions": {"open(x)": "openLatch(x) | openHandle(x)"}}),
]


# ---------------------------------------------------------------------------
# Evaluation
# ---------------------------------------------------------------------------

def _value(verifier, phi) -> Optional[bool]:
    from sitkit.sitcalc.formulas import Not
    if verifier.evaluate_initial(phi):
        return True
    if verifier.evaluate_initial(Not(phi)):
        return False
    return None


def evaluate_hl(theory, action: str, fluents: List[str]) -> Dict[str, Optional[bool]]:
    """Executability of ``action(door1)`` in S0 and, if executable, the value of
    each fluent after it, on the HL theory."""
    from sitkit.sitcalc.terms import Sort, Const, ActionConst, DoTerm, S0
    from sitkit.sitcalc.formulas import Poss, PredicateFluent
    from sitkit.smt.verifier import Verifier

    door1 = Const("door1", Sort(OBJ))
    act = ActionConst(action, (door1,))
    v = Verifier(theory)
    out = {"executable": _value(v, Poss(act, S0()))}
    if out["executable"]:
        for f in fluents:
            out[f] = _value(v, PredicateFluent(f, (door1,), DoTerm(act, S0())))
    return out


def evaluate_ll(theory, mapping, action: str, fluents: List[str]) -> Dict[str, Optional[bool]]:
    """The same quantities on the LL theory, through the mapped program."""
    from sitkit.sitcalc.terms import Sort, Const, ActionConst, S0
    from sitkit.sitcalc.formulas import Top, Not, SuppressedPredicateFluent
    from sitkit.sitcalc.regression import regress_through_program
    from sitkit.sitcalc.situation_ops import suppress_situation
    from sitkit.smt.verifier import Verifier

    door1 = Const("door1", Sort(OBJ))
    program = mapping.map_action(ActionConst(action, (door1,)))
    v = Verifier(theory)
    premises = [suppress_situation(ax) for ax in theory.initial_axioms]

    def value(goal):
        # R[goal, delta]: some execution of delta from S0 ends in goal. For the
        # actions here every execution reaches the same HL state, so true means
        # the fluent holds afterwards and false that it does not.
        reduced = suppress_situation(regress_through_program(goal, program, S0(), theory))
        if v.entails(premises, reduced):
            return True
        if v.entails(premises, Not(reduced)):
            return False
        return None

    out = {"executable": value(Top())}
    if out["executable"]:
        for f in fluents:
            out[f] = value(mapping.map_formula(SuppressedPredicateFluent(f, (door1,))))
    return out


def run_case(label, theory_file, chain_file, init_fluents, action, hl_fluents, expect,
             ll_mapping, simplify: bool):
    from sitkit.io.loader import load_theory, load_mapping

    base = yaml.safe_load((EXAMPLES / theory_file).read_text(encoding="utf-8"))
    chain = yaml.safe_load((EXAMPLES / chain_file).read_text(encoding="utf-8"))
    records = []
    for values in itertools.product((True, False), repeat=len(init_fluents)):
        init = dict(zip(init_fluents, values))
        spec = dict(base)
        spec["initial"] = [f"{'' if v else '~'}{f}(door1)" for f, v in init.items()]
        ll = load_theory(spec)
        final, _, _, _ = run_steps(ll, chain["steps"], EXAMPLES, simplify)
        got = evaluate_hl(final, action, hl_fluents)
        wanted = expect(init)
        ll_values = evaluate_ll(ll, load_mapping(ll_mapping, ll), action, hl_fluents)
        for key in wanted:
            records.append({
                "case": label,
                "simplify": simplify,
                "initial": ", ".join(f"{'' if v else '~'}{f}" for f, v in init.items()),
                "check": "executable" if key == "executable" else f"{key} after {action}",
                "expected": wanted[key],
                "hl": got.get(key),
                "passed": got.get(key) == wanted[key],
                "ll_cross_check": ll_values.get(key),
            })
    return records


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", help="output folder (default repro/results/<today>)")
    args = parser.parse_args(argv)
    out = results_dir(args.out)
    write_environment(out)

    records = []
    for simplify in (False, True):
        for case in CASES:
            records.extend(run_case(*case, simplify=simplify))

    passed = sum(r["passed"] for r in records)
    cross = sum(r["ll_cross_check"] == r["expected"] for r in records)
    summary = {"checks": len(records), "passed": passed, "ll_cross_check_agrees": cross}
    for simplify in (False, True):
        for label, *_ in CASES:
            rs = [r for r in records if r["case"] == label and r["simplify"] == simplify]
            print(f"{label:<17} simplify={str(simplify):<5} "
                  f"{sum(r['passed'] for r in rs)}/{len(rs)} passed")
    print(f"total: {passed}/{len(records)} passed; "
          f"LL cross-check agrees on {cross}/{len(records)}")
    write_json(out / "door_checks.json", {"summary": summary, "checks": records})
    write_csv(out / "door_checks.csv", records)
    print(f"wrote {out / 'door_checks.json'} and {out / 'door_checks.csv'}")
    return 0 if passed == len(records) else 1


if __name__ == "__main__":
    raise SystemExit(main())
