"""Demo: functional fluents & arithmetic (the accommodation example, paper appendix).

Drives the paper's reward-points example through the *actual* synthesis
operations, exercising the functional-fluent machinery (functional successor
state axioms, functional regression, integer/order reasoning in Z3):

  D^{ta01}  --DPabs(bookHotelRoom)-->            D^{ta02}
            --AddHLfluents(BookedHotelRoom)-->
            --DropLLfluents(Selected,Paid)-->     D^{ta03}
            --AddHLfluents(HasRewardBenefit)-->   (D^{ta03+})

The LL theory carries a functional fluent ``rewardPointsBalance(c,h)`` that
``applyHotelReward`` increases by 100. DPabs synthesizes ``bookHotelRoom``'s
functional effect ``HasRewardPlan & rb(s)=p  ->  rb(do)=p+100`` and the
corresponding functional SSA (the synthesized conditions are verbose but
SMT-equivalent to the paper's).

The headline result -- the one-step Markovianity check for abstracting the
numeric balance -- is shown last: dropping ``rewardPointsBalance`` (and the
bookkeeping fluent ``AppliedHotelReward``) passes the check while the reward
updates are monotone, but adding a non-monotone ``redeemRewardPoints`` (-100)
action makes it fail, with a countermodel: two LL states agreeing on every HL
fluent that diverge on the hidden balance (the paper's argument that this mapping
is not Markovian).

Assembling D^{ta04} (dropping ``rewardPointsBalance``) is supported:
the dropped integer fluent is eliminated from the verbose synthesized
``HasRewardBenefit`` conditions by **integer quantifier-elimination** (Z3's ``qe``
tactic) and read back into the AST by the Z3->AST decoder. Boolean forgetting (used
for the predicate drop of Selected/Paid) does not extend to an infinite-domain
functional fluent; QE does. The result is sound (equivalence-gated) but *not*
complete -- dropping the balance removes the initial axiom that pins
``HasRewardBenefit`` at S0.
"""

import copy

from sitkit.io.printing import (
    pp, pp_functional_successor_state_axiom, pp_functional_effect_axiom,
)
from sitkit.sitcalc.terms import (
    Sort, Var, SituationVar, ActionVar, NUMBER, IntLiteral, Plus, Minus,
    FunctionalFluentTerm,
)
from sitkit.sitcalc.formulas import (
    PredicateFluent, SuppressedPredicateFluent, SuppressedFunctionalFluent,
    Comparison, Eq, Top, And,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, FunctionalFluentPattern,
    ActionPreconditionAxiom, EffectAxiom, FunctionalEffectAxiom,
)
from sitkit.sitcalc.symbols import (
    ActionSymbol, PredicateFluentSymbol, FunctionalFluentSymbol,
)
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.ssa import gen_reiter_ssas, gen_functional_reiter_ssas
from sitkit.golog.programs import PrimAction, Seq, if_then
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents
from absynth.drop_ll_fluents import (
    drop_ll_fluents, is_markovian, markovian_countermodel,
)

OBJ = Sort("Object")
s = SituationVar("s")
a = ActionVar("a")
c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
p, y = Var("p", NUMBER), Var("y", NUMBER)


def _derive_ssas(th):
    fps = tuple(
        PredicateFluentPattern(f.name, tuple(Var(f"x{i+1}", srt) for i, srt in enumerate(f.arg_sorts)))
        for f in th.fluents.values()
    )
    for ssa in gen_reiter_ssas(fps, tuple(th.effect_axioms), a, s):
        th.add_successor_state_axiom(ssa)
    ffps = tuple(
        FunctionalFluentPattern(
            f.name, tuple(Var(f"x{i+1}", srt) for i, srt in enumerate(f.arg_sorts)),
            Var("y", f.result_sort), f.result_sort)
        for f in th.functional_fluents.values()
    )
    for ssa in gen_functional_reiter_ssas(ffps, tuple(th.functional_effect_axioms), a, s):
        th.add_functional_successor_state_axiom(ssa)


def ll_theory():
    th = BasicActionTheory("D_ta01")
    for n in ("selectHotelRoom", "payHotelRoom", "applyHotelReward", "bookAirBnbRoom"):
        th.register_action(ActionSymbol(n, (OBJ, OBJ, OBJ)))
    for n, ar in [
        ("AvailableHotelRoom", 2), ("AvailableAirBnbRoom", 2), ("Hotel", 1), ("AirBnb", 1),
        ("HotelRoom", 1), ("AirBnbRoom", 1), ("Customer", 1), ("HasRewardPlan", 2),
        ("PayMethodAvail", 2), ("SelectedHotelRoom", 3), ("PaidHotelRoom", 3),
        ("AppliedHotelReward", 3), ("BookedAirBnbRoom", 3),
    ]:
        th.register_fluent(PredicateFluentSymbol(n, (OBJ,) * ar))
    th.register_functional_fluent(FunctionalFluentSymbol("rewardPointsBalance", (OBJ, OBJ), NUMBER))

    def F(n, *args):
        return PredicateFluent(n, tuple(args), s)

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

    P = lambda n, *args: PredicateFluentPattern(n, tuple(args))
    A = lambda n: ActionPattern(n, (c, r, h))
    th.add_effect_axiom(EffectAxiom(True, A("selectHotelRoom"), P("SelectedHotelRoom", c, r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(False, A("payHotelRoom"), P("AvailableHotelRoom", r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, A("payHotelRoom"), P("PaidHotelRoom", c, r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, A("applyHotelReward"), P("AppliedHotelReward", c, r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(False, A("bookAirBnbRoom"), P("AvailableAirBnbRoom", r, h), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, A("bookAirBnbRoom"), P("BookedAirBnbRoom", c, r, h), s, Top()))

    # functional effect: applyHotelReward adds 100 reward points.
    patt = FunctionalFluentPattern("rewardPointsBalance", (c, h), y, NUMBER)
    th.add_functional_effect_axiom(FunctionalEffectAxiom(
        A("applyHotelReward"), patt, s,
        Eq(FunctionalFluentTerm("rewardPointsBalance", (c, h), s, NUMBER), p),
        Plus(p, IntLiteral(100))))

    # state constraint: the balance is non-negative (the updates stay monotone).
    from sitkit.sitcalc.formulas import Forall
    th.add_state_constraint(Forall((c, h), Comparison(
        ">=", FunctionalFluentTerm("rewardPointsBalance", (c, h), s, NUMBER), IntLiteral(0))))

    _derive_ssas(th)
    return th


def book_mapping():
    m = RefinementMapping()
    m.map_action_to("bookHotelRoom", (c, r, h), Seq(
        PrimAction("selectHotelRoom", (c, r, h)),
        Seq(
            if_then(SuppressedPredicateFluent("HasRewardPlan", (c, h)),
                    PrimAction("applyHotelReward", (c, r, h))),
            PrimAction("payHotelRoom", (c, r, h)),
        )))
    return m


def redeem_action(th):
    """Add a non-monotone ``redeemRewardPoints`` (-100) action (paper's failure)."""
    th = copy.deepcopy(th)
    th.register_action(ActionSymbol("redeemRewardPoints", (OBJ, OBJ, OBJ)))
    th.add_precondition_axiom(ActionPreconditionAxiom(
        ActionPattern("redeemRewardPoints", (c, r, h)), s,
        Comparison(">=", FunctionalFluentTerm("rewardPointsBalance", (c, h), s, NUMBER), IntLiteral(100))))
    patt = FunctionalFluentPattern("rewardPointsBalance", (c, h), y, NUMBER)
    th.add_functional_effect_axiom(FunctionalEffectAxiom(
        ActionPattern("redeemRewardPoints", (c, r, h)), patt, s,
        Eq(FunctionalFluentTerm("rewardPointsBalance", (c, h), s, NUMBER), p),
        Minus(p, IntLiteral(100))))
    th.functional_ssas.clear()
    ffps = tuple(
        FunctionalFluentPattern(
            f.name, tuple(Var(f"x{i+1}", srt) for i, srt in enumerate(f.arg_sorts)),
            Var("y", f.result_sort), f.result_sort)
        for f in th.functional_fluents.values()
    )
    for ssa in gen_functional_reiter_ssas(ffps, tuple(th.functional_effect_axioms), a, s):
        th.add_functional_successor_state_axiom(ssa)
    return th


def main():
    ta01 = ll_theory()

    # --- D^{ta01} -> D^{ta02}: DPabs introduces bookHotelRoom (functional effect) ---
    ta02 = dpabs(
        ta01, book_mapping(),
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02")
    print("=" * 70)
    print("D^{ta02}: DPabs synthesizes bookHotelRoom's functional reward effect")
    print("=" * 70)
    for e in ta02.functional_effect_axioms:
        print("  effect:", pp_functional_effect_axiom(e))
    for ssa in ta02.functional_ssas.values():
        print("  SSA:   ", pp_functional_successor_state_axiom(ssa))
    print("  validate:", ta02.validate() or "OK")

    # --- D^{ta02} -> D^{ta03}: add BookedHotelRoom, drop Selected/Paid ---
    m2 = RefinementMapping()
    m2.map_fluent_to("BookedHotelRoom", (c, r, h), And((
        SuppressedPredicateFluent("SelectedHotelRoom", (c, r, h)),
        SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))))
    ta02p = add_hl_fluents(ta02, m2, new_fluents=["BookedHotelRoom"], name="D_ta02+")
    ta03 = drop_ll_fluents(ta02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03")
    print("\n" + "=" * 70)
    print("D^{ta03}: + BookedHotelRoom, drop Selected/Paid (forgetting); rb kept")
    print("=" * 70)
    print("  fluents:", list(ta03.fluents.keys()))
    print("  functional fluents:", list(ta03.functional_fluents.keys()))
    print("  validate:", ta03.validate() or "OK")

    # --- D^{ta03}: add HasRewardBenefit = HasRewardPlan & rewardPointsBalance >= 100 ---
    m3 = RefinementMapping()
    m3.map_fluent_to("HasRewardBenefit", (c, h), And((
        SuppressedPredicateFluent("HasRewardPlan", (c, h)),
        Comparison(">=", SuppressedFunctionalFluent("rewardPointsBalance", (c, h), NUMBER), IntLiteral(100)))))
    ta03p = add_hl_fluents(ta03, m3, new_fluents=["HasRewardBenefit"], name="D_ta03+")
    print("\n" + "=" * 70)
    print("D^{ta03+}: AddHLfluents synthesizes HasRewardBenefit via functional regression")
    print("=" * 70)
    print("  HasRewardBenefit effect (positive, on bookHotelRoom) -- verbose but sound:")
    for e in ta03p.effect_axioms:
        if e.fluent.name == "HasRewardBenefit" and e.action.name == "bookHotelRoom" and e.positive:
            from sitkit.io.printing import pp_formula
            print("   ", pp_formula(e.condition))

    # --- D^{ta04}: drop the integer balance via integer forgetting ---
    from absynth.drop_ll_fluents import is_complete_drop
    from sitkit.io.printing import pp_formula
    drop = ["AppliedHotelReward", "rewardPointsBalance"]
    # simplify_conditions=True runs each emitted condition through SMT simplification
    # modulo the pre-drop Phi_sc & Phi_m: integer QE eliminates the leftover balance
    # existentials, collapsing the verbose conditions to the paper's clean forms.
    ta04 = drop_ll_fluents(ta03p, m3, drop, name="D_ta04", simplify_conditions=True)
    print("\n" + "=" * 70)
    print("D^{ta04}: DropLLfluents removes the integer balance via integer QE")
    print("=" * 70)
    print("  functional fluents (rb gone):", list(ta04.functional_fluents.keys()))
    print("  validate:", ta04.validate() or "OK")
    pos = next(e.condition for e in ta04.effect_axioms
               if e.fluent.name == "HasRewardBenefit" and e.action.name == "bookHotelRoom" and e.positive)
    print("  bookHotelRoom's HasRewardBenefit+ condition (simplified modulo Phi_sc & Phi_m):")
    print("   ", pp_formula(pos))
    print("  sound, but complete?", is_complete_drop(ta03p, ta04, m3),
          "(the rb-dependent HasRewardBenefit(S0) axiom is dropped)")

    # --- The one-step Markovianity check: dropping the numeric balance ---
    print("\n" + "=" * 70)
    print("One-step Markovianity check: may we drop AppliedHotelReward + rewardPointsBalance?")
    print("=" * 70)
    print("  monotone updates  -> Markovian:", is_markovian(ta03p, m3, drop))

    ta03r = add_hl_fluents(redeem_action(ta03), m3, new_fluents=["HasRewardBenefit"], name="D_ta03r+")
    print("  + redeemRewardPoints (-100) -> Markovian:", is_markovian(ta03r, m3, drop))
    cm = markovian_countermodel(ta03r, m3, drop)
    print("  countermodel (two LL states agreeing on every HL fluent, diverging on the\n"
          "  hidden balance after redeem):")
    print(cm)


if __name__ == "__main__":
    main()
