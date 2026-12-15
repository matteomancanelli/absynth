"""Demo: DropLLfluents (state abstraction by dropping LL fluents, paper Thm 6).

Three runs:

1. **Door (clean).** Add ``Accessible(x) = Open(x)`` then drop ``Open``. Because
   ``Accessible`` fully captures ``Open`` the mapping passes the one-step
   Markovianity check, and every
   occurrence of ``Open`` (e.g. in ``Accessible``'s effect condition ``~Open &
   Unlocked``) is rewritten to ``Accessible``. The result no longer mentions
   ``Open`` at all.

2. **Markovianity failure.** A tiny domain where an action's effect on a kept
   fluent depends on a *hidden* LL fluent that the summary cannot distinguish.
   Dropping it would be unsound, so the one-step Markovianity check (a
   conservative diagnostic, see :mod:`absynth.drop_ll_fluents`) fails and the
   tool returns a countermodel: the two LL states the abstraction cannot tell
   apart -- the same shape of failure as the paper's ``redeemRewardPoints``
   example.

3. **Travel (chained).** ``D^{ta01}`` --DPabs--> ``D^{ta02}`` --AddHLfluents-->
   (BookedHotelRoom) --DropLLfluents--> ``D^{ta03}``, dropping ``SelectedHotelRoom``
   and ``PaidHotelRoom``. The synthesized conditions are verbose but sound (cleaning
   them to the paper's hand-written form needs functional fluents / deeper SMT
   reasoning, see ``functional.py``).
"""

from sitkit.io.printing import pp
from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, SituationVar, ActionVar
from sitkit.sitcalc.formulas import (
    PredicateFluent, SuppressedPredicateFluent, Top, And, Or,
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
    drop_ll_fluents, is_markovian, markovian_countermodel, DropFluentError,
)

OBJ = Sort("Object")
s = SituationVar("s")
a = ActionVar("a")


def _add_reiter_ssas(theory):
    patterns = tuple(
        PredicateFluentPattern(f.name, tuple(Var(f"x{i+1}", srt) for i, srt in enumerate(f.arg_sorts)))
        for f in theory.fluents.values()
    )
    for ssa in gen_reiter_ssas(patterns, tuple(theory.effect_axioms), a, s):
        theory.add_successor_state_axiom(ssa)


# ===========================================================================
# 1. Door:  add Accessible = Open, then drop Open
# ===========================================================================

def door_theory():
    x = Var("x", OBJ)
    th = BasicActionTheory("door")
    th.register_action(ActionSymbol("unlock", (OBJ,)))
    th.register_action(ActionSymbol("push", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("HasKey", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("Unlocked", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("Open", (OBJ,)))
    th.add_precondition_axiom(
        ActionPreconditionAxiom(ActionPattern("unlock", (x,)), s, PredicateFluent("HasKey", (x,), s)))
    th.add_precondition_axiom(
        ActionPreconditionAxiom(ActionPattern("push", (x,)), s, PredicateFluent("Unlocked", (x,), s)))
    th.add_effect_axiom(EffectAxiom(True, ActionPattern("unlock", (x,)), PredicateFluentPattern("Unlocked", (x,)), s, Top()))
    th.add_effect_axiom(EffectAxiom(True, ActionPattern("push", (x,)), PredicateFluentPattern("Open", (x,)), s, Top()))
    _add_reiter_ssas(th)
    return th


def door_demo():
    x = Var("x", OBJ)
    m = RefinementMapping()
    m.map_fluent_to("Accessible", (x,), SuppressedPredicateFluent("Open", (x,)))
    plus = add_hl_fluents(door_theory(), m, new_fluents=["Accessible"], name="door+")

    print("=" * 70)
    print("DOOR:  add Accessible(x) = Open(x), then DROP Open")
    print("=" * 70)
    print("Markovian (one-step check):", is_markovian(plus, m, ["Open"]))
    hl = drop_ll_fluents(plus, m, ["Open"], name="door^h")
    print("Fluents:", list(hl.fluents.keys()))
    pp(hl)


# ===========================================================================
# 2. Markovianity failure  (redeemRewardPoints-style)
# ===========================================================================

def failure_demo():
    x = Var("x", OBJ)
    th = BasicActionTheory("hidden")
    th.register_action(ActionSymbol("act", (OBJ,)))
    for n in ("Hidden", "Other", "Flag", "Summary"):
        th.register_fluent(PredicateFluentSymbol(n, (OBJ,)))
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("act", (x,)), s, Top()))
    # Flag becomes true exactly when the hidden fluent held -- an effect on a kept
    # fluent that depends on detail the summary throws away.
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("act", (x,)), PredicateFluentPattern("Flag", (x,)), s,
        PredicateFluent("Hidden", (x,), s)))
    _add_reiter_ssas(th)

    m = RefinementMapping()
    # Summary only tells us whether Hidden OR Other holds -- not which.
    m.map_fluent_to("Summary", (x,), Or((
        SuppressedPredicateFluent("Hidden", (x,)),
        SuppressedPredicateFluent("Other", (x,)),
    )))

    print("\n" + "=" * 70)
    print("FAILURE:  drop Hidden when an action effect depends on it")
    print("=" * 70)
    print("Markovian (one-step check):", is_markovian(th, m, ["Hidden"]))
    try:
        drop_ll_fluents(th, m, ["Hidden"], name="hidden^h")
    except DropFluentError as e:
        print("Refused (as expected):", e)
        cm = markovian_countermodel(th, m, ["Hidden"])
        print("Countermodel (two LL states agreeing on HL fluents):")
        print(cm)


# ===========================================================================
# 3. Travel:  D^{ta01} -> D^{ta02} -> +BookedHotelRoom -> drop Selected/Paid
# ===========================================================================

def travel_theory():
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
    _add_reiter_ssas(th)
    return th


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


def travel_demo():
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)

    ta02 = dpabs(
        travel_theory(), travel_mapping(),
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02",
    )
    m = RefinementMapping()
    m.map_fluent_to("BookedHotelRoom", (c, r, h), SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))
    ta02p = add_hl_fluents(ta02, m, new_fluents=["BookedHotelRoom"], name="D_ta02+")

    print("\n" + "=" * 70)
    print("TRAVEL:  drop SelectedHotelRoom + PaidHotelRoom  ->  D^{ta03}")
    print("=" * 70)
    print("Markovian (one-step check):",
          is_markovian(ta02p, m, ["SelectedHotelRoom", "PaidHotelRoom"]))
    ta03 = drop_ll_fluents(
        ta02p, m, ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03",
    )
    print("Fluents:", list(ta03.fluents.keys()))
    pp(ta03)


if __name__ == "__main__":
    door_demo()
    failure_demo()
    travel_demo()
