"""DPabs: deterministic-program action abstraction (paper, Thm 4).

The 'door' domain is small enough that the synthesized axioms come out fully
clean, so we assert them exactly. The paper's 'travel booking' step is asserted
structurally (which fluents get which-polarity effect axioms, what is kept /
dropped) -- its conditions are logically correct but verbose (cleaning them to
the paper's hand-written form needs the SMT layer).
"""

import pytest

from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, SituationVar, ActionVar, ActionConst, DoTerm
from sitkit.sitcalc.formulas import (
    PredicateFluent, SuppressedPredicateFluent, Top, And, Or, Not, Eq,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom, EffectAxiom,
)
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.ssa import gen_reiter_ssas
from sitkit.golog.programs import PrimAction, Seq, if_then
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import (
    dpabs, synthesize_precondition, synthesize_effects,
    primitive_action_names, affected_fluents,
)

OBJ = Sort("Object")
s = SituationVar("s")
a = ActionVar("a")


def _derive_ssas(theory):
    patterns = tuple(
        PredicateFluentPattern(f.name, tuple(Var(f"x{i+1}", srt) for i, srt in enumerate(f.arg_sorts)))
        for f in theory.fluents.values()
    )
    for ssa in gen_reiter_ssas(patterns, tuple(theory.effect_axioms), a, s):
        theory.add_successor_state_axiom(ssa)


# ===========================================================================
# Door domain  (clean -> exact assertions)
# ===========================================================================

@pytest.fixture
def door_ll():
    x = Var("x", OBJ)
    th = BasicActionTheory("door")
    th.register_action(ActionSymbol("unlock", (OBJ,)))
    th.register_action(ActionSymbol("push", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("HasKey", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("Unlocked", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("Open", (OBJ,)))
    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("unlock", (x,)), s, PredicateFluent("HasKey", (x,), s)))
    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("push", (x,)), s, PredicateFluent("Unlocked", (x,), s)))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("unlock", (x,)), PredicateFluentPattern("Unlocked", (x,)), s, Top()))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("push", (x,)), PredicateFluentPattern("Open", (x,)), s, Top()))
    _derive_ssas(th)
    return th


@pytest.fixture
def door_hl(door_ll):
    x = Var("x", OBJ)
    m = RefinementMapping()
    m.map_action_to("enter", (x,), Seq(PrimAction("unlock", (x,)), PrimAction("push", (x,))))
    return dpabs(door_ll, m, new_actions=["enter"], dropped_actions=["unlock", "push"], name="door^h")


def test_door_signature(door_hl):
    # The two LL actions are dropped, the HL action takes their place.
    assert set(door_hl.actions) == {"enter"}
    # Fluents are unchanged.
    assert set(door_hl.fluents) == {"HasKey", "Unlocked", "Open"}


def test_door_precondition_is_R_true(door_hl):
    # Poss(enter(x), s) == R[True, unlock(x); push(x)] == HasKey(x, s).
    x = Var("x", OBJ)
    pre = door_hl.get_precondition_axiom("enter")
    assert pre.action == ActionPattern("enter", (x,))
    assert pre.rhs == PredicateFluent("HasKey", (x,), s)


def test_door_effect_axioms_exact(door_hl):
    x = Var("x", OBJ)
    enter = ActionPattern("enter", (x,))
    # Both fluents become true under enter, guarded by ~F & HasKey; no negatives.
    expected = {
        ("Unlocked", True): And((Not(PredicateFluent("Unlocked", (x,), s)),
                                 PredicateFluent("HasKey", (x,), s))),
        ("Open", True): And((Not(PredicateFluent("Open", (x,), s)),
                             PredicateFluent("HasKey", (x,), s))),
    }
    got = {(e.fluent.name, e.positive): e.condition for e in door_hl.effect_axioms}
    assert got == expected
    # Every effect axiom is attributed to enter(x).
    assert all(e.action == enter for e in door_hl.effect_axioms)


def test_door_ssa_for_affected_fluent(door_hl):
    x = Var("x", OBJ)
    enter = ActionConst("enter", (x,))
    ssa = door_hl.get_ssa("Unlocked")
    assert ssa.rhs == Or((
        And((Eq(a, enter),
             Not(PredicateFluent("Unlocked", (x,), s)),
             PredicateFluent("HasKey", (x,), s))),
        PredicateFluent("Unlocked", (x,), s),
    ))


def test_door_inertial_fluent_unchanged(door_hl):
    # HasKey is unaffected by enter -> inertial SSA.
    x1 = Var("x1", OBJ)
    ssa = door_hl.get_ssa("HasKey")
    assert ssa.rhs == PredicateFluent("HasKey", (x1,), s)


def test_door_hl_validates(door_hl):
    # The synthesized theory is well-formed (sorts/arities/free vars/coverage).
    assert door_hl.validate() == []


# ===========================================================================
# Travel booking  D^{ta01} -> D^{ta02}  (predicate fragment -> structural)
# ===========================================================================

@pytest.fixture
def travel_ll():
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    th = BasicActionTheory("D_ta01")
    for name in ("selectHotelRoom", "payHotelRoom", "applyHotelReward", "bookAirBnbRoom"):
        th.register_action(ActionSymbol(name, (OBJ, OBJ, OBJ)))
    for name, ar in [
        ("AvailableHotelRoom", 2), ("AvailableAirBnbRoom", 2), ("Hotel", 1), ("AirBnb", 1),
        ("HotelRoom", 1), ("AirBnbRoom", 1), ("Customer", 1), ("HasRewardPlan", 2),
        ("PayMethodAvail", 2), ("SelectedHotelRoom", 3), ("PaidHotelRoom", 3),
        ("AppliedHotelReward", 3), ("BookedAirBnbRoom", 3),
    ]:
        th.register_fluent(PredicateFluentSymbol(name, (OBJ,) * ar))

    def F(name, *args):
        return PredicateFluent(name, tuple(args), s)

    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("selectHotelRoom", (c, r, h)), s,
        And((F("AvailableHotelRoom", r, h), F("Hotel", h), F("HotelRoom", r), F("Customer", c)))))
    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("payHotelRoom", (c, r, h)), s,
        And((F("SelectedHotelRoom", c, r, h), F("PayMethodAvail", c, h), F("Hotel", h),
             F("HotelRoom", r), F("Customer", c)))))
    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("applyHotelReward", (c, r, h)), s,
        And((F("SelectedHotelRoom", c, r, h), F("HasRewardPlan", c, h),
             F("HotelRoom", r), F("Customer", c)))))
    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("bookAirBnbRoom", (c, r, h)), s,
        And((F("AvailableAirBnbRoom", r, h), F("PayMethodAvail", c, h), F("Customer", c),
             F("AirBnb", h), F("AirBnbRoom", r)))))

    P = lambda name, *args: PredicateFluentPattern(name, tuple(args))
    A = lambda name: ActionPattern(name, (c, r, h))
    th.add_effect_axiom(EffectAxiom(True, A("selectHotelRoom"), P("SelectedHotelRoom", c, r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(False, A("payHotelRoom"), P("AvailableHotelRoom", r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, A("payHotelRoom"), P("PaidHotelRoom", c, r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, A("applyHotelReward"), P("AppliedHotelReward", c, r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(False, A("bookAirBnbRoom"), P("AvailableAirBnbRoom", r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, A("bookAirBnbRoom"), P("BookedAirBnbRoom", c, r, h), s, Top()))
    _derive_ssas(th)
    return th


@pytest.fixture
def travel_mapping():
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    m = RefinementMapping()
    m.map_action_to("bookHotelRoom", (c, r, h), Seq(
        PrimAction("selectHotelRoom", (c, r, h)),
        Seq(
            if_then(SuppressedPredicateFluent("HasRewardPlan", (c, h)),
                    PrimAction("applyHotelReward", (c, r, h))),
            PrimAction("payHotelRoom", (c, r, h)),
        ),
    ))
    return m


@pytest.fixture
def travel_hl(travel_ll, travel_mapping):
    return dpabs(
        travel_ll, travel_mapping,
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02",
    )


def test_travel_signature(travel_hl):
    # bookHotelRoom replaces the three dropped LL actions; bookAirBnbRoom is kept.
    assert set(travel_hl.actions) == {"bookHotelRoom", "bookAirBnbRoom"}
    for dropped in ("selectHotelRoom", "payHotelRoom", "applyHotelReward"):
        assert dropped not in travel_hl.actions
    # Fluents are unchanged (13 of them).
    assert len(travel_hl.fluents) == 13


def test_travel_kept_action_axioms_preserved(travel_hl, travel_ll):
    # bookAirBnbRoom's precondition and effect axioms are carried over verbatim.
    assert travel_hl.get_precondition_axiom("bookAirBnbRoom") == \
        travel_ll.get_precondition_axiom("bookAirBnbRoom")
    kept = {(e.fluent.name, e.positive) for e in travel_hl.effect_axioms
            if e.action.name == "bookAirBnbRoom"}
    assert kept == {("AvailableAirBnbRoom", False), ("BookedAirBnbRoom", True)}


def test_travel_synthesized_effect_polarities(travel_hl):
    # The four genuine effects of bookHotelRoom, and nothing spurious.
    got = {(e.fluent.name, e.positive) for e in travel_hl.effect_axioms
           if e.action.name == "bookHotelRoom"}
    assert got == {
        ("SelectedHotelRoom", True),
        ("AvailableHotelRoom", False),
        ("PaidHotelRoom", True),
        ("AppliedHotelReward", True),
    }


def test_travel_reward_effect_is_conditional(travel_hl):
    # AppliedHotelReward only fires when HasRewardPlan holds (it lives in the
    # then-branch of the conditional), so its condition mentions HasRewardPlan.
    eff = next(e for e in travel_hl.effect_axioms
               if e.action.name == "bookHotelRoom" and e.fluent.name == "AppliedHotelReward")
    names = _fluent_names(eff.condition)
    assert "HasRewardPlan" in names


def test_travel_precondition_mentions_key_fluents(travel_hl):
    # R[True, bookHotelRoom] must require the room available and a pay method.
    pre = travel_hl.get_precondition_axiom("bookHotelRoom")
    names = _fluent_names(pre.rhs)
    assert {"AvailableHotelRoom", "PayMethodAvail", "Hotel", "HotelRoom", "Customer"} <= names


def test_travel_every_fluent_has_an_ssa(travel_hl):
    assert set(travel_hl.successor_state_axioms) == set(travel_hl.fluents)


def test_travel_hl_validates(travel_hl):
    # The synthesized D^{ta02} is well-formed (no stray free vars, full coverage).
    assert travel_hl.validate() == []


# ===========================================================================
# Helper functions
# ===========================================================================

def test_primitive_action_names(travel_mapping):
    prog = travel_mapping.actions["bookHotelRoom"].program
    assert primitive_action_names(prog) == {"selectHotelRoom", "applyHotelReward", "payHotelRoom"}


def test_affected_fluents_restricts_to_touched(travel_ll):
    # Only fluents touched by the program's LL actions are candidates.
    affected = affected_fluents(travel_ll, {"selectHotelRoom", "applyHotelReward", "payHotelRoom"})
    assert set(affected) == {
        "SelectedHotelRoom", "AppliedHotelReward", "AvailableHotelRoom", "PaidHotelRoom",
    }


def test_synthesize_effects_drops_false_conditions(door_ll):
    # On the door, enter only *adds* facts -> no negative effect axioms survive.
    x = Var("x", OBJ)
    effs = synthesize_effects(
        ActionPattern("enter", (x,)),
        Seq(PrimAction("unlock", (x,)), PrimAction("push", (x,))),
        door_ll,
    )
    assert all(e.positive for e in effs)
    assert {e.fluent.name for e in effs} == {"Unlocked", "Open"}


# ---------------------------------------------------------------------------

def _fluent_names(formula):
    """All fluent / predicate names occurring in a formula (test helper)."""
    from sitkit.sitcalc.traversal import immediate_subformulas
    out = set()
    if isinstance(formula, (PredicateFluent, SuppressedPredicateFluent)):
        out.add(formula.name)
    for sub in immediate_subformulas(formula):
        out |= _fluent_names(sub)
    return out
