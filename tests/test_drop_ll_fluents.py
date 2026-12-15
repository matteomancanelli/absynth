"""DropLLfluents: state abstraction by dropping LL fluents (paper, Thm 6).

The 'door' domain is clean enough to assert the dropped-fluent result exactly. A
small 'hidden' domain reproduces the failure of the one-step Markovianity check
that the paper's ``redeemRewardPoints`` example exhibits, with a returned
countermodel. The travel
continuation (drop ``SelectedHotelRoom`` / ``PaidHotelRoom`` to reach ``D^{ta03}``)
is asserted structurally -- its conditions are sound but verbose.
"""

import pytest

from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, SituationVar, ActionVar, ActionConst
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
from absynth.add_hl_fluents import add_hl_fluents
from absynth.drop_ll_fluents import (
    drop_ll_fluents, is_markovian, markovian_countermodel, is_complete_drop,
    eliminate_dropped_fluents, fluent_names, prime_formula, DropFluentError,
)

OBJ = Sort("Object")
s = SituationVar("s")
a = ActionVar("a")
x = Var("x", OBJ)


def _derive_ssas(theory):
    patterns = tuple(
        PredicateFluentPattern(f.name, tuple(Var(f"x{i+1}", srt) for i, srt in enumerate(f.arg_sorts)))
        for f in theory.fluents.values()
    )
    for ssa in gen_reiter_ssas(patterns, tuple(theory.effect_axioms), a, s):
        theory.add_successor_state_axiom(ssa)


# ===========================================================================
# Door:  add Accessible = Open, then drop Open  (clean -> exact assertions)
# ===========================================================================

@pytest.fixture
def door_ll():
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
def door_mapping():
    m = RefinementMapping()
    m.map_fluent_to("Accessible", (x,), SuppressedPredicateFluent("Open", (x,)))
    return m


@pytest.fixture
def door_plus(door_ll, door_mapping):
    return add_hl_fluents(door_ll, door_mapping, new_fluents=["Accessible"], name="door+")


@pytest.fixture
def door_hl(door_plus, door_mapping):
    return drop_ll_fluents(door_plus, door_mapping, ["Open"], name="door^h")


def test_door_is_markovian(door_plus, door_mapping):
    # Accessible fully captures Open, so dropping Open is Markovian.
    assert is_markovian(door_plus, door_mapping, ["Open"])
    assert markovian_countermodel(door_plus, door_mapping, ["Open"]) is None


def test_door_signature(door_hl):
    # Open is gone; actions and the other fluents remain.
    assert set(door_hl.actions) == {"unlock", "push"}
    assert set(door_hl.fluents) == {"HasKey", "Unlocked", "Accessible"}


def test_door_no_dropped_fluent_anywhere(door_hl):
    # The defining property of the step: nothing mentions Open any more.
    for axset in (
        door_hl.initial_axioms,
        door_hl.state_constraints,
        [p.rhs for p in door_hl.precondition_axioms.values()],
        [e.condition for e in door_hl.effect_axioms],
        [ssa.rhs for ssa in door_hl.successor_state_axioms.values()],
    ):
        for f in axset:
            assert "Open" not in fluent_names(f)


def test_door_accessible_effect_rewritten(door_hl):
    # Accessible's effect condition ~Open & Unlocked is rewritten to ~Accessible & Unlocked.
    eff = next(e for e in door_hl.effect_axioms if e.fluent.name == "Accessible")
    assert eff.positive is True
    assert eff.action == ActionPattern("push", (x,))
    assert eff.condition == And((
        Not(PredicateFluent("Accessible", (x,), s)),
        PredicateFluent("Unlocked", (x,), s),
    ))


def test_door_open_effect_axiom_dropped(door_hl):
    # The effect axiom whose affected fluent is Open is gone.
    assert all(e.fluent.name != "Open" for e in door_hl.effect_axioms)


def test_door_accessible_ssa(door_hl):
    ssa = door_hl.get_ssa("Accessible")
    assert ssa.rhs == Or((
        And((Eq(a, ActionConst("push", (x,))),
             Not(PredicateFluent("Accessible", (x,), s)),
             PredicateFluent("Unlocked", (x,), s))),
        PredicateFluent("Accessible", (x,), s),
    ))


def test_door_preconditions_unchanged(door_hl, door_ll):
    for name in ("unlock", "push"):
        assert door_hl.get_precondition_axiom(name) == door_ll.get_precondition_axiom(name)


def test_door_every_surviving_fluent_has_an_ssa(door_hl):
    assert set(door_hl.successor_state_axioms) == set(door_hl.fluents)


def test_door_hl_validates(door_hl):
    assert door_hl.validate() == []


def test_door_drop_is_not_complete(door_plus, door_hl, door_mapping):
    # Completeness needs m(D^h_S0) |= D^l_S0 (Thm 6, last clause). Dropping the
    # initial axiom Accessible <-> Open removes the only thing pinning the initial
    # state, so the drop is sound but not complete.
    assert not is_complete_drop(door_plus, door_hl, door_mapping)


# ===========================================================================
# Markovianity failure  (redeemRewardPoints-style)
# ===========================================================================

@pytest.fixture
def hidden_theory():
    th = BasicActionTheory("hidden")
    th.register_action(ActionSymbol("act", (OBJ,)))
    for n in ("Hidden", "Other", "Flag", "Summary"):
        th.register_fluent(PredicateFluentSymbol(n, (OBJ,)))
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("act", (x,)), s, Top()))
    # Flag becomes true exactly when the hidden fluent held.
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("act", (x,)), PredicateFluentPattern("Flag", (x,)), s,
        PredicateFluent("Hidden", (x,), s)))
    _derive_ssas(th)
    return th


@pytest.fixture
def hidden_mapping():
    m = RefinementMapping()
    m.map_fluent_to("Summary", (x,), Or((
        SuppressedPredicateFluent("Hidden", (x,)),
        SuppressedPredicateFluent("Other", (x,)),
    )))
    return m


def test_hidden_not_markovian(hidden_theory, hidden_mapping):
    assert not is_markovian(hidden_theory, hidden_mapping, ["Hidden"])
    assert markovian_countermodel(hidden_theory, hidden_mapping, ["Hidden"]) is not None


def test_drop_refuses_non_markovian(hidden_theory, hidden_mapping):
    with pytest.raises(DropFluentError) as exc:
        drop_ll_fluents(hidden_theory, hidden_mapping, ["Hidden"])
    assert exc.value.countermodel is not None


def test_dropping_uncovered_other_is_markovian(hidden_theory, hidden_mapping):
    # 'Other' appears in no action effect/precondition, so it can be dropped:
    # the action 'act' is the only one and its effect depends on Hidden, not Other.
    assert is_markovian(hidden_theory, hidden_mapping, ["Other"])


# ===========================================================================
# Elimination unit tests
# ===========================================================================

def test_eliminate_single_atom():
    m = RefinementMapping()
    m.map_fluent_to("Accessible", (x,), SuppressedPredicateFluent("Open", (x,)))
    cond = And((Not(SuppressedPredicateFluent("Open", (x,))), SuppressedPredicateFluent("Lit", (x,))))
    out = eliminate_dropped_fluents(cond, m, {"Open"})
    assert out == And((Not(SuppressedPredicateFluent("Accessible", (x,))),
                       SuppressedPredicateFluent("Lit", (x,))))
    assert "Open" not in fluent_names(out)


def test_eliminate_conjunctive_definition():
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    m = RefinementMapping()
    m.map_fluent_to("Booked", (c, r, h), And((
        SuppressedPredicateFluent("Selected", (c, r, h)),
        SuppressedPredicateFluent("Paid", (c, r, h)),
    )))
    cond = And((
        SuppressedPredicateFluent("Selected", (c, r, h)),
        SuppressedPredicateFluent("X", (c,)),
        SuppressedPredicateFluent("Paid", (c, r, h)),
    ))
    out = eliminate_dropped_fluents(cond, m, {"Selected", "Paid"})
    assert "Selected" not in fluent_names(out) and "Paid" not in fluent_names(out)
    assert "Booked" in fluent_names(out)


def test_eliminate_leaves_unmatched_occurrence():
    # A lone Paid cannot match the conjunctive definition Selected & Paid.
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    m = RefinementMapping()
    m.map_fluent_to("Booked", (c, r, h), And((
        SuppressedPredicateFluent("Selected", (c, r, h)),
        SuppressedPredicateFluent("Paid", (c, r, h)),
    )))
    cond = Not(SuppressedPredicateFluent("Paid", (c, r, h)))
    out = eliminate_dropped_fluents(cond, m, {"Selected", "Paid"})
    assert "Paid" in fluent_names(out)


def test_drop_raises_on_residual_dropped_fluent():
    # Booked = Selected & Paid, but an effect condition mentions a lone Paid that
    # cannot be eliminated -> the drop is refused with a residual diagnostic.
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    th = BasicActionTheory("t")
    th.register_action(ActionSymbol("act", (OBJ, OBJ, OBJ)))
    for n in ("Selected", "Paid", "Booked", "Tracked"):
        th.register_fluent(PredicateFluentSymbol(n, (OBJ, OBJ, OBJ)))
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("act", (c, r, h)), s, Top()))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("act", (c, r, h)), PredicateFluentPattern("Tracked", (c, r, h)), s,
        PredicateFluent("Paid", (c, r, h), s)))
    _derive_ssas(th)
    m = RefinementMapping()
    m.map_fluent_to("Booked", (c, r, h), And((
        SuppressedPredicateFluent("Selected", (c, r, h)),
        SuppressedPredicateFluent("Paid", (c, r, h)),
    )))
    with pytest.raises(DropFluentError) as exc:
        drop_ll_fluents(th, m, ["Selected", "Paid"], check_markovian=False)
    assert exc.value.residual is not None and "Paid" in exc.value.residual


def test_prime_only_touches_fluents():
    f = And((SuppressedPredicateFluent("F", (x,)), Eq(x, x)))
    primed = prime_formula(f)
    assert primed.parts[0] == SuppressedPredicateFluent("F$prime", (x,))
    assert primed.parts[1] == Eq(x, x)  # the equality is untouched


# ===========================================================================
# Travel:  D^{ta01} -> D^{ta02} -> +BookedHotelRoom -> drop Selected/Paid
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
def travel_book_mapping():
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
def travel_fluent_mapping():
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    m = RefinementMapping()
    m.map_fluent_to("BookedHotelRoom", (c, r, h), SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))
    return m


@pytest.fixture
def travel_ta02p(travel_ll, travel_book_mapping, travel_fluent_mapping):
    ta02 = dpabs(
        travel_ll, travel_book_mapping,
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02",
    )
    return add_hl_fluents(ta02, travel_fluent_mapping, new_fluents=["BookedHotelRoom"], name="D_ta02+")


@pytest.fixture
def travel_ta03(travel_ta02p, travel_fluent_mapping):
    return drop_ll_fluents(
        travel_ta02p, travel_fluent_mapping,
        ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03",
    )


def test_travel_is_markovian(travel_ta02p, travel_fluent_mapping):
    assert is_markovian(travel_ta02p, travel_fluent_mapping,
                        ["SelectedHotelRoom", "PaidHotelRoom"])


def test_travel_signature(travel_ta03, travel_ta02p):
    assert set(travel_ta03.actions) == set(travel_ta02p.actions)
    assert set(travel_ta03.fluents) == set(travel_ta02p.fluents) - {"SelectedHotelRoom", "PaidHotelRoom"}


def test_travel_no_dropped_fluent_anywhere(travel_ta03):
    dropped = {"SelectedHotelRoom", "PaidHotelRoom"}
    for f in [p.rhs for p in travel_ta03.precondition_axioms.values()]:
        assert not (fluent_names(f) & dropped)
    for e in travel_ta03.effect_axioms:
        assert not (fluent_names(e.condition) & dropped)
        assert e.fluent.name not in dropped
    for ssa in travel_ta03.successor_state_axioms.values():
        assert not (fluent_names(ssa.rhs) & dropped)


def test_travel_booked_ssa_shape(travel_ta03):
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    ssa = travel_ta03.get_ssa("BookedHotelRoom")
    assert isinstance(ssa.rhs, Or)
    pos, frame = ssa.rhs.parts
    assert frame == PredicateFluent("BookedHotelRoom", (c, r, h), s)
    assert Eq(a, ActionConst("bookHotelRoom", (c, r, h))) in pos.parts


def test_travel_every_surviving_fluent_has_an_ssa(travel_ta03):
    assert set(travel_ta03.successor_state_axioms) == set(travel_ta03.fluents)


def test_travel_ta03_validates(travel_ta03):
    assert travel_ta03.validate() == []
