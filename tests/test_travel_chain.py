"""Integration test: the reward-points chain D^{ta01}..D^{ta03+} and the
one-step Markovianity check (monotone vs. the redeemRewardPoints failure).

Reuses the theory/mapping builders from ``examples/functional.py`` so the example
and the test stay in lock-step.
"""

import importlib.util
import pathlib

from sitkit.sitcalc.terms import (
    Var, NUMBER, IntLiteral, Plus, SuppressedFunctionalFluent, Sort,
)
from sitkit.sitcalc.formulas import (
    And, Not, Eq, Comparison, SuppressedPredicateFluent,
)
from sitkit.sitcalc.situation_ops import suppress_situation
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents
from absynth.drop_ll_fluents import (
    drop_ll_fluents, is_markovian, markovian_countermodel,
)
from sitkit.smt.verifier import Verifier

# Load examples/functional.py as a module.
_EX = pathlib.Path(__file__).resolve().parents[1] / "examples" / "functional.py"
_spec = importlib.util.spec_from_file_location("ex_functional", _EX)
ex = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ex)

OBJ = Sort("Object")
c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)


def _ta02():
    return dpabs(
        ex.ll_theory(), ex.book_mapping(),
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02")


def _booked_mapping():
    m = RefinementMapping()
    m.map_fluent_to("BookedHotelRoom", (c, r, h), And((
        SuppressedPredicateFluent("SelectedHotelRoom", (c, r, h)),
        SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))))
    return m


def _benefit_mapping():
    m = RefinementMapping()
    m.map_fluent_to("HasRewardBenefit", (c, h), And((
        SuppressedPredicateFluent("HasRewardPlan", (c, h)),
        Comparison(">=", SuppressedFunctionalFluent("rewardPointsBalance", (c, h), NUMBER), IntLiteral(100)))))
    return m


# ---------------------------------------------------------------------------
# D^{ta02}: DPabs synthesizes the functional reward effect + SSA
# ---------------------------------------------------------------------------

def test_ta02_has_functional_reward_effect_and_ssa():
    ta02 = _ta02()
    assert "rewardPointsBalance" in ta02.functional_ssas
    # exactly one functional effect axiom (bookHotelRoom on rewardPointsBalance)
    feffs = [e for e in ta02.functional_effect_axioms if e.fluent.name == "rewardPointsBalance"]
    assert len(feffs) == 1
    assert feffs[0].action.name == "bookHotelRoom"
    assert ta02.validate() == []


def test_ta02_reward_effect_condition_implies_increment():
    """The synthesized condition is verbose, but SMT-equivalently it sets the new
    value to old + 100 (the paper's HasRewardPlan & rb(s)=p -> rb(do)=p+100)."""
    ta02 = _ta02()
    eff = next(e for e in ta02.functional_effect_axioms if e.fluent.name == "rewardPointsBalance")
    # eff.value is the result variable y; eff.condition pins y to rb(s)+100.
    rb = SuppressedFunctionalFluent("rewardPointsBalance", (c, h), NUMBER)
    increment = Eq(eff.value, Plus(rb, IntLiteral(100)))
    v = Verifier(ta02)
    assert v.entails([suppress_situation(eff.condition)], increment)


# ---------------------------------------------------------------------------
# D^{ta03}: AddHLfluents(BookedHotelRoom) + DropLLfluents(Selected, Paid)
# ---------------------------------------------------------------------------

def test_ta03_drops_predicates_keeps_functional_fluent():
    ta02 = _ta02()
    m2 = _booked_mapping()
    ta02p = add_hl_fluents(ta02, m2, new_fluents=["BookedHotelRoom"], name="D_ta02+")
    assert is_markovian(ta02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"])
    ta03 = drop_ll_fluents(ta02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03")

    assert "SelectedHotelRoom" not in ta03.fluents
    assert "PaidHotelRoom" not in ta03.fluents
    assert "BookedHotelRoom" in ta03.fluents
    # the functional fluent and its SSA survive the predicate drop
    assert "rewardPointsBalance" in ta03.functional_fluents
    assert "rewardPointsBalance" in ta03.functional_ssas
    # no dropped fluent occurs anywhere in the assembled theory
    assert ta03.validate() == []


# ---------------------------------------------------------------------------
# D^{ta03+}: HasRewardBenefit synthesized via functional regression
# ---------------------------------------------------------------------------

def _ta03():
    ta02 = _ta02()
    m2 = _booked_mapping()
    ta02p = add_hl_fluents(ta02, m2, new_fluents=["BookedHotelRoom"], name="D_ta02+")
    return drop_ll_fluents(ta02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03")


def test_has_reward_benefit_effect_synthesized():
    ta03 = _ta03()
    ta03p = add_hl_fluents(ta03, _benefit_mapping(), new_fluents=["HasRewardBenefit"], name="D_ta03+")
    assert "HasRewardBenefit" in ta03p.fluents
    benefit = [e for e in ta03p.effect_axioms if e.fluent.name == "HasRewardBenefit"]
    # bookHotelRoom can make it true (positive effect synthesized via functional regression)
    assert any(e.positive and e.action.name == "bookHotelRoom" for e in benefit)


# ---------------------------------------------------------------------------
# The one-step Markovianity check: dropping the numeric balance
# ---------------------------------------------------------------------------

def test_dropping_balance_is_markovian_when_monotone():
    ta03 = _ta03()
    m3 = _benefit_mapping()
    ta03p = add_hl_fluents(ta03, m3, new_fluents=["HasRewardBenefit"], name="D_ta03+")
    assert is_markovian(ta03p, m3, ["AppliedHotelReward", "rewardPointsBalance"])


def test_redeem_breaks_markovianity_with_countermodel():
    ta03 = _ta03()
    m3 = _benefit_mapping()
    ta03r = add_hl_fluents(ex.redeem_action(ta03), m3, new_fluents=["HasRewardBenefit"], name="D_ta03r+")
    drop = ["AppliedHotelReward", "rewardPointsBalance"]
    assert not is_markovian(ta03r, m3, drop)
    assert markovian_countermodel(ta03r, m3, drop) is not None


# ---------------------------------------------------------------------------
# D^{ta04}: dropping the integer balance via integer forgetting
# ---------------------------------------------------------------------------

def _ta03p():
    ta03 = _ta03()
    m3 = _benefit_mapping()
    return add_hl_fluents(ta03, m3, new_fluents=["HasRewardBenefit"], name="D_ta03+"), m3


def test_ta04_assembles_dropping_the_integer_balance():
    """Drop the integer fluent rewardPointsBalance
    (and the bookkeeping AppliedHotelReward). Integer quantifier-elimination
    removes the balance from the synthesized HasRewardBenefit conditions."""
    ta03p, m3 = _ta03p()
    ta04 = drop_ll_fluents(ta03p, m3, ["AppliedHotelReward", "rewardPointsBalance"], name="D_ta04")

    # the integer fluent is gone, the abstraction validates
    assert "rewardPointsBalance" not in ta04.functional_fluents
    assert "AppliedHotelReward" not in ta04.fluents
    assert "HasRewardBenefit" in ta04.fluents
    assert ta04.validate() == []
    # no surviving axiom mentions the dropped balance
    from absynth.drop_ll_fluents import fluent_names
    from sitkit.sitcalc.situation_ops import suppress_situation as supp
    for eff in ta04.effect_axioms + list(ta04.functional_effect_axioms):
        assert "rewardPointsBalance" not in fluent_names(supp(eff.condition))


def test_ta04_benefit_condition_is_semantically_clean():
    """Although syntactically verbose (the carried-through QE/regression caveat),
    bookHotelRoom's positive HasRewardBenefit condition is SMT-equivalent (under
    Phi_sc & Phi_m) to the clean abstract form: executable & HasRewardPlan & it
    did not already hold (booking adds 100 to a non-negative balance)."""
    ta03p, m3 = _ta03p()
    ta04 = drop_ll_fluents(ta03p, m3, ["AppliedHotelReward", "rewardPointsBalance"], name="D_ta04")

    pos = next(suppress_situation(e.condition) for e in ta04.effect_axioms
               if e.fluent.name == "HasRewardBenefit" and e.action.name == "bookHotelRoom" and e.positive)
    clean = And((
        SuppressedPredicateFluent("AvailableHotelRoom", (r, h)),
        SuppressedPredicateFluent("Hotel", (h,)),
        SuppressedPredicateFluent("HotelRoom", (r,)),
        SuppressedPredicateFluent("Customer", (c,)),
        SuppressedPredicateFluent("PayMethodAvail", (c, h)),
        SuppressedPredicateFluent("HasRewardPlan", (c, h)),
        Not(SuppressedPredicateFluent("HasRewardBenefit", (c, h))),
    ))
    # Phi_m for rb still relates HasRewardBenefit to the balance, so check under ta03p's mapping.
    v = Verifier(ta03p, m3)
    assert v.equivalent(pos, clean)


def test_ta04_simplify_modulo_emits_the_clean_paper_form():
    """``simplify_modulo`` collapses the verbose integer-QE condition to the clean
    form: bookHotelRoom's HasRewardBenefit+ becomes exactly
    Available & Hotel & HotelRoom & Customer & PayMethodAvail & HRP & ~HRB.

    (This is the per-condition core of ``drop_ll_fluents(simplify_conditions=True)``;
    see ``examples/functional.py`` for the full-theory pass.)"""
    ta03p, m3 = _ta03p()
    ta04 = drop_ll_fluents(ta03p, m3, ["AppliedHotelReward", "rewardPointsBalance"], name="D_ta04")
    pos = next(suppress_situation(e.condition) for e in ta04.effect_axioms
               if e.fluent.name == "HasRewardBenefit" and e.action.name == "bookHotelRoom" and e.positive)
    cleaned = Verifier(ta03p, m3).simplify_modulo(pos)
    expected = And((
        SuppressedPredicateFluent("AvailableHotelRoom", (r, h)),
        SuppressedPredicateFluent("Hotel", (h,)),
        SuppressedPredicateFluent("HotelRoom", (r,)),
        SuppressedPredicateFluent("Customer", (c,)),
        SuppressedPredicateFluent("PayMethodAvail", (c, h)),
        SuppressedPredicateFluent("HasRewardPlan", (c, h)),
        Not(SuppressedPredicateFluent("HasRewardBenefit", (c, h))),
    ))
    # equal up to conjunct ordering / associativity
    assert isinstance(cleaned, And) and set(cleaned.parts) == set(expected.parts)


def test_ta04_drop_is_sound_but_not_complete():
    """The balance drop is sound (it assembles) but *not* complete (Thm 6 last
    clause): the initial axiom HasRewardBenefit(x,S0) == HRP & rb(x,S0)>=100
    mentions the dropped balance, so it is removed, leaving the abstract initial
    state under-determined about HasRewardBenefit -- there is no rb-free way to
    pin its S0 value. ``is_complete_drop`` reports this."""
    from absynth.drop_ll_fluents import is_complete_drop
    ta03p, m3 = _ta03p()
    ta04 = drop_ll_fluents(ta03p, m3, ["AppliedHotelReward", "rewardPointsBalance"], name="D_ta04")
    assert not is_complete_drop(ta03p, ta04, m3)


# ---------------------------------------------------------------------------
# D^{ta05}: abstracting the *nondeterministic* bookAccommodation program (paper, appendix)
# ---------------------------------------------------------------------------

def _ta05():
    """D^{ta03} --Determinize(delta_BA) + DPabs--> D^{ta05}. Returns
    ``(theory, resolution_params, hl_action_pattern)``."""
    from sitkit.io.loader import load_mapping
    from sitkit.golog.determinize import determinize
    from sitkit.sitcalc.axioms import ActionPattern
    ta03 = _ta03()
    m_nd = load_mapping({"actions": {"bookAccommodation(c,ac)":
        "(Hotel(ac)?; pi r. bookHotelRoom(c,r,ac)) "
        "| (AirBnb(ac)?; pi r. bookAirBnbRoom(c,r,ac))"}}, ta03)
    entry = m_nd.actions["bookAccommodation"]
    det = determinize(entry.program, avoid={p.name for p in entry.params})
    res = det.pick_params + det.branch_params
    dm = RefinementMapping()
    dm.map_action_to("bookAccommodation", entry.params + res, det.program)
    ta05 = dpabs(ta03, dm, new_actions=["bookAccommodation"],
                 dropped_actions=["bookHotelRoom", "bookAirBnbRoom"], name="D_ta05")
    return ta05, res, ActionPattern("bookAccommodation", entry.params)


def test_delta_BA_determinizes_to_the_paper_form():
    from sitkit.io.loader import load_mapping
    from sitkit.golog.determinize import determinize
    from sitkit.golog.programs import IfThenElse, Seq, TestFormula, PrimAction
    from sitkit.sitcalc.terms import IntLiteral, NUMBER
    from sitkit.sitcalc.formulas import Eq, SuppressedPredicateFluent
    ac = Var("ac", OBJ)
    y1, y2, z1 = Var("y1", OBJ), Var("y2", OBJ), Var("z1", NUMBER)
    ta03 = _ta03()
    m_nd = load_mapping({"actions": {"bookAccommodation(c,ac)":
        "(Hotel(ac)?; pi r. bookHotelRoom(c,r,ac)) "
        "| (AirBnb(ac)?; pi r. bookAirBnbRoom(c,r,ac))"}}, ta03)
    det = determinize(m_nd.actions["bookAccommodation"].program, avoid={"c", "ac"})
    assert det.pick_params == (y1, y2) and det.branch_params == (z1,)
    assert det.program == IfThenElse(
        Eq(z1, IntLiteral(0)),
        Seq(TestFormula(SuppressedPredicateFluent("Hotel", (ac,))),
            PrimAction("bookHotelRoom", (c, y1, ac))),
        Seq(TestFormula(SuppressedPredicateFluent("AirBnb", (ac,))),
            PrimAction("bookAirBnbRoom", (c, y2, ac))),
    )


def test_ta05_has_precondition_and_six_effect_axioms():
    ta05, res, _ = _ta05()
    assert ta05.validate() == []
    assert "bookAccommodation" in ta05.precondition_axioms
    assert "bookHotelRoom" not in ta05.actions and "bookAirBnbRoom" not in ta05.actions
    preds = [e for e in ta05.effect_axioms if e.action.name == "bookAccommodation"]
    funcs = [e for e in ta05.functional_effect_axioms if e.action.name == "bookAccommodation"]
    # the paper's D^{ta05}: six effect axioms (five predicate + the functional one)
    assert len(preds) + len(funcs) == 6
    assert {e.fluent.name for e in funcs} == {"rewardPointsBalance"}


def test_ta05_precondition_is_guarded_by_the_branch_parameter():
    from sitkit.sitcalc.formulas import Or
    from sitkit.sitcalc.substitution import free_object_vars
    ta05, res, _ = _ta05()
    rhs = ta05.precondition_axioms["bookAccommodation"].rhs
    # Poss splits on z1 = 0 (hotel branch) vs ~(z1 = 0) (airbnb branch).
    assert isinstance(rhs, Or)
    assert "z1" in {v.name for v in free_object_vars(rhs)}


def test_ta05_parameters_are_not_independent_with_countermodel():
    from absynth.nondet import params_independent, param_dependence_countermodel
    ta05, res, _ = _ta05()
    # The paper's narrative: the effects depend on which room was picked, so the
    # parameters cannot be suppressed without further state abstraction.
    assert not params_independent(ta05, "bookAccommodation", res)
    dep = param_dependence_countermodel(ta05, "bookAccommodation", res)
    assert dep is not None and dep.model is not None


def test_ta05_suppress_params_raises_on_the_dependence():
    from absynth.nondet import suppress_params, ParamDependenceError
    import pytest
    ta05, res, hl = _ta05()
    with pytest.raises(ParamDependenceError):
        suppress_params(ta05, hl, "bookAccommodation", res)
