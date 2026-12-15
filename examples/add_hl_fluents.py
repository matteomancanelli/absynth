"""Demo: AddHLfluents (state/predicate fluent abstraction, paper Thm 5).

Two runs:

1. A small "door" domain where the synthesized axioms come out fully clean:
   introduce one HL fluent ``Accessible(x) = Open(x)`` over the LL theory whose
   only actions are ``unlock(x)`` / ``push(x)``. Only ``push`` can make a door
   open, so ``Accessible`` gets a single (positive) effect axiom under ``push``.

2. The paper's travel-booking continuation: starting from ``D^{ta02}`` (itself
   the DPabs output), introduce the HL fluent ``BookedHotelRoom(c,r,h) =
   PaidHotelRoom(c,r,h)`` (a room is booked once it is paid for). The action
   ``bookHotelRoom`` is the only one that makes ``PaidHotelRoom`` true, so it is
   the only one that makes ``BookedHotelRoom`` true. The synthesized condition is
   logically correct but more verbose than the paper's (cleaning it to the
   paper's hand-written form needs the LL theory and SMT).
"""

from sitkit.io.printing import pp
from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, SituationVar, ActionVar, S0
from sitkit.sitcalc.formulas import PredicateFluent, SuppressedPredicateFluent, Top, And, Not
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom, EffectAxiom,
)
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.ssa import gen_reiter_ssas
from sitkit.golog.programs import PrimAction, Seq, if_then
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents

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
# 1. Door domain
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
    th = door_theory()
    m = RefinementMapping()
    # Accessible(x) holds exactly when the door is open.
    m.map_fluent_to("Accessible", (x,), SuppressedPredicateFluent("Open", (x,)))
    hl = add_hl_fluents(th, m, new_fluents=["Accessible"], name="door^h")
    print("=" * 70)
    print("DOOR:  add HL fluent  Accessible(x) = Open(x)")
    print("=" * 70)
    pp(hl)


# ===========================================================================
# 2. Travel booking  D^{ta02} -> (add BookedHotelRoom)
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
    # First the DPabs step D^{ta01} -> D^{ta02} (introduce bookHotelRoom).
    ta02 = dpabs(
        travel_theory(), travel_mapping(),
        new_actions=["bookHotelRoom"],
        dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
        name="D_ta02",
    )

    # Then the AddHLfluents step: BookedHotelRoom(c,r,h) = PaidHotelRoom(c,r,h).
    c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)
    m = RefinementMapping()
    m.map_fluent_to("BookedHotelRoom", (c, r, h), SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))
    hl = add_hl_fluents(ta02, m, new_fluents=["BookedHotelRoom"], name="D_ta02+")

    print("\n" + "=" * 70)
    print("TRAVEL (on D^{ta02}):  add HL fluent  BookedHotelRoom(c,r,h) = PaidHotelRoom(c,r,h)")
    print("=" * 70)
    print("Fluents:", list(hl.fluents.keys()))
    pp(hl)


if __name__ == "__main__":
    door_demo()
    travel_demo()
