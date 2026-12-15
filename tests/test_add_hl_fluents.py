"""AddHLfluents: state/predicate fluent abstraction (paper, Thm 5).

The 'door' domain is small enough that the synthesized axioms come out fully
clean, so we assert them exactly. The paper's 'travel booking' continuation
(adding ``BookedHotelRoom`` on top of the DPabs output ``D^{ta02}``) is asserted
structurally -- its conditions are logically correct but verbose (cleaning them
to the paper's hand-written form needs the SMT layer).
"""

import pytest

from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, SituationVar, ActionVar, ActionConst, S0
from sitkit.sitcalc.formulas import (
    PredicateFluent, SuppressedPredicateFluent, Top, And, Or, Not, Eq, Iff, Forall,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom, EffectAxiom,
)
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.ssa import gen_reiter_ssas
from sitkit.golog.programs import PrimAction, Seq, if_then
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents, synthesize_fluent_effects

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
    # Accessible(x) holds exactly when the door is open.
    m.map_fluent_to("Accessible", (x,), SuppressedPredicateFluent("Open", (x,)))
    return add_hl_fluents(door_ll, m, new_fluents=["Accessible"], name="door^h")


def test_door_signature(door_hl):
    # Actions are unchanged; the new fluent joins the LL ones.
    assert set(door_hl.actions) == {"unlock", "push"}
    assert set(door_hl.fluents) == {"HasKey", "Unlocked", "Open", "Accessible"}


def test_door_initial_axiom_defines_new_fluent(door_hl):
    # F(x, S0) == m(F(x))[S0], universally closed over the fluent's parameters.
    x = Var("x", OBJ)
    expected = Forall((x,), Iff(
        PredicateFluent("Accessible", (x,), S0()),
        PredicateFluent("Open", (x,), S0()),
    ))
    assert expected in door_hl.initial_axioms


def test_door_precondition_axioms_unchanged(door_hl, door_ll):
    # Actions are untouched -> their precondition axioms carry over verbatim.
    for name in ("unlock", "push"):
        assert door_hl.get_precondition_axiom(name) == door_ll.get_precondition_axiom(name)


def test_door_new_fluent_effect_axioms_exact(door_hl):
    # Only push can open a door, so Accessible gets a single positive effect axiom
    # under push, guarded by ~Open & Poss(push) = ~Open & Unlocked. No negatives,
    # and unlock makes no difference (its positive condition collapses to False).
    x = Var("x", OBJ)
    new = [e for e in door_hl.effect_axioms if e.fluent.name == "Accessible"]
    assert len(new) == 1
    eff = new[0]
    assert eff.positive is True
    assert eff.action == ActionPattern("push", (x,))
    assert eff.condition == And((
        Not(PredicateFluent("Open", (x,), s)),
        PredicateFluent("Unlocked", (x,), s),
    ))


def test_door_ll_effect_axioms_preserved(door_hl):
    # The LL fluents' own effect axioms are carried over unchanged.
    kept = {(e.fluent.name, e.positive) for e in door_hl.effect_axioms
            if e.fluent.name in ("Unlocked", "Open")}
    assert kept == {("Unlocked", True), ("Open", True)}


def test_door_new_fluent_ssa_exact(door_hl):
    x = Var("x", OBJ)
    push = ActionConst("push", (x,))
    ssa = door_hl.get_ssa("Accessible")
    assert ssa.rhs == Or((
        And((Eq(a, push),
             Not(PredicateFluent("Open", (x,), s)),
             PredicateFluent("Unlocked", (x,), s))),
        PredicateFluent("Accessible", (x,), s),
    ))


def test_door_ll_fluent_ssas_unchanged(door_hl):
    # Adding a fluent does not change the SSAs of the existing fluents.
    x = Var("x", OBJ)
    assert door_hl.get_ssa("Open").rhs == Or((
        Eq(a, ActionConst("push", (x,))),
        PredicateFluent("Open", (x,), s),
    ))


def test_door_hl_validates(door_hl):
    assert door_hl.validate() == []


# ===========================================================================
# Travel booking  D^{ta02} -> add BookedHotelRoom  (predicate fragment)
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
def travel_ta02(travel_ll, travel_mapping):
    # The DPabs output, which is the LL theory for this AddHLfluents step.
    return dpabs(
        travel_ll, travel_mapping,
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02",
    )


@pytest.fixture
def travel_hl(travel_ta02):
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    m = RefinementMapping()
    m.map_fluent_to("BookedHotelRoom", (c, r, h), SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))
    return add_hl_fluents(travel_ta02, m, new_fluents=["BookedHotelRoom"], name="D_ta02+")


def test_travel_signature(travel_hl, travel_ta02):
    # Actions unchanged; exactly one new fluent on top of D^{ta02}'s fluents.
    assert set(travel_hl.actions) == set(travel_ta02.actions)
    assert set(travel_hl.fluents) == set(travel_ta02.fluents) | {"BookedHotelRoom"}


def test_travel_initial_axiom(travel_hl):
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    expected = Forall((c, r, h), Iff(
        PredicateFluent("BookedHotelRoom", (c, r, h), S0()),
        PredicateFluent("PaidHotelRoom", (c, r, h), S0()),
    ))
    assert expected in travel_hl.initial_axioms


def test_travel_new_fluent_effect_only_under_bookHotelRoom(travel_hl):
    # bookHotelRoom is the only action that makes PaidHotelRoom (hence Booked-
    # HotelRoom) true; bookAirBnbRoom cannot, so its conditions drop to False.
    effs = [e for e in travel_hl.effect_axioms if e.fluent.name == "BookedHotelRoom"]
    assert {(e.action.name, e.positive) for e in effs} == {("bookHotelRoom", True)}


def test_travel_new_fluent_effect_mentions_paid(travel_hl):
    # The synthesized condition tracks the defining fluent PaidHotelRoom.
    eff = next(e for e in travel_hl.effect_axioms if e.fluent.name == "BookedHotelRoom")
    assert "PaidHotelRoom" in _fluent_names(eff.condition)


def test_travel_new_fluent_ssa_shape(travel_hl):
    # BookedHotelRoom(...,do(a,s)) == (a = bookHotelRoom(c,r,h) & <cond>) | Booked...(s).
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    ssa = travel_hl.get_ssa("BookedHotelRoom")
    assert isinstance(ssa.rhs, Or)
    pos, frame = ssa.rhs.parts
    assert frame == PredicateFluent("BookedHotelRoom", (c, r, h), s)
    assert isinstance(pos, And)
    assert Eq(a, ActionConst("bookHotelRoom", (c, r, h))) in pos.parts


def test_travel_ll_axioms_preserved(travel_hl, travel_ta02):
    # The carried-over theory (preconditions + existing fluents' SSAs) is intact.
    for name in travel_ta02.actions:
        assert travel_hl.get_precondition_axiom(name) == travel_ta02.get_precondition_axiom(name)
    for fname in travel_ta02.fluents:
        assert travel_hl.get_ssa(fname) == travel_ta02.get_ssa(fname)


def test_travel_every_fluent_has_an_ssa(travel_hl):
    assert set(travel_hl.successor_state_axioms) == set(travel_hl.fluents)


def test_travel_hl_validates(travel_hl):
    assert travel_hl.validate() == []


# ===========================================================================
# Unit: synthesize_fluent_effects drop-if-False
# ===========================================================================

def test_synthesize_drops_false_conditions(door_ll):
    # Accessible(x) = Open(x): unlock cannot open a door, so unlock yields no
    # surviving effect axiom; push yields exactly one (positive).
    x = Var("x", OBJ)
    fluent = PredicateFluentPattern("Accessible", (x,))
    defn = SuppressedPredicateFluent("Open", (x,))

    unlock = synthesize_fluent_effects(ActionPattern("unlock", (x,)), fluent, defn, door_ll)
    push = synthesize_fluent_effects(ActionPattern("push", (x,)), fluent, defn, door_ll)

    assert unlock == ()
    assert len(push) == 1 and push[0].positive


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
