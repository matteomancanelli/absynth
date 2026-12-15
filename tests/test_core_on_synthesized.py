"""Construction tests moved out of sitkit's test_smt, test_loader and test_serialize.

They exercise sitkit's verifier, loader and serializer on theories produced by the
abstraction operations, so they live with the operations.
"""

from pathlib import Path

import yaml

from sitkit.io.loader import load_theory, load_mapping
from sitkit.io.serialize import theory_to_dict
from sitkit.smt.verifier import Verifier
from sitkit.sitcalc.situation_ops import suppress_situation
from sitkit.sitcalc.terms import Sort, Var
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents
from absynth.drop_ll_fluents import drop_ll_fluents, is_markovian


YAML_DIR = Path(__file__).resolve().parent.parent / "examples" / "yaml"
OBJ = Sort("Object")
x = Var("x", OBJ)


def reload_through_yaml(theory):
    """Dump to the schema and load back (via a real YAML string, not just a dict)."""
    text = yaml.safe_dump(theory_to_dict(theory), sort_keys=False)
    return load_theory(yaml.safe_load(text))


def test_simplify_pass_preserves_state_constraints():
    """Regression: the condition-simplification pass must not collapse a state
    constraint to True. Phi_sc is part of the verifier's background, so a
    constraint simplified against the full background would trivially entail
    itself and vanish -- silently weakening the theory (and, e.g., breaking a
    later Markovianity check that relied on it). See simplify_pass leave-one-out."""
    from sitkit.sitcalc.terms import SituationVar, ActionVar
    from sitkit.sitcalc.formulas import Forall, PredicateFluent
    from sitkit.sitcalc.symbols import PredicateFluentSymbol
    from sitkit.sitcalc.theory import BasicActionTheory
    from absynth.simplify_pass import simplify_conditions_in_place

    s = SituationVar("s")
    th = BasicActionTheory("t")
    th.register_fluent(PredicateFluentSymbol("P", (OBJ,)))
    # A *contingent* constraint: valid only as an assumption, not on its own.
    constraint = Forall((x,), PredicateFluent("P", (x,), s))
    th.add_state_constraint(constraint)

    simplify_conditions_in_place(th, Verifier(th), s)

    assert th.state_constraints == [constraint], (
        "state constraint was altered/dropped by the simplification pass")



def test_travel_chain_via_loader():
    th = load_theory(YAML_DIR / "travel.yaml")
    m1 = load_mapping(
        {"actions": {"bookHotelRoom(c,r,h)":
                     "selectHotelRoom(c,r,h); if HasRewardPlan(c,h) then applyHotelReward(c,r,h) endif; payHotelRoom(c,r,h)"}},
        th,
    )
    ta02 = dpabs(th, m1, new_actions=["bookHotelRoom"],
                 dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"], name="D_ta02")
    assert ta02.validate() == []

    m2 = load_mapping({"fluents": {"BookedHotelRoom(c,r,h)": "SelectedHotelRoom(c,r,h) & PaidHotelRoom(c,r,h)"}}, ta02)
    ta02p = add_hl_fluents(ta02, m2, new_fluents=["BookedHotelRoom"], name="D_ta02+")
    assert is_markovian(ta02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"])
    ta03 = drop_ll_fluents(ta02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03")
    assert ta03.validate() == []
    assert "SelectedHotelRoom" not in ta03.fluents and "PaidHotelRoom" not in ta03.fluents
    assert "rewardPointsBalance" in ta03.functional_fluents



def test_roundtrip_of_a_synthesized_theory():
    """The case that matters for `run --out`: the input is *synthesized*, not authored."""
    from sitkit.io.loader import load_mapping
    from absynth.dpabs import dpabs

    base = load_theory(YAML_DIR / "door.yaml")
    mapping = load_mapping({"actions": {"enter(x)": "unlock(x); push(x)"}}, base)
    hl = dpabs(base, mapping, new_actions=["enter"],
               dropped_actions=["unlock", "push"], name="door_h1")

    back = reload_through_yaml(hl)
    back.assert_valid()
    assert set(back.actions) == {"enter"}
    v = Verifier(hl)
    for fluent, axiom in hl.successor_state_axioms.items():
        assert v.equivalent(suppress_situation(axiom.rhs),
                            suppress_situation(back.successor_state_axioms[fluent].rhs)), fluent
