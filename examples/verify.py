"""The SMT/verification core in action.

Three things the verifier buys us:

  1. Plain validity / equivalence over the situation-suppressed fragment --
     including *collapsing* the verbose-but-correct conditions DPabs and
     AddHLfluents emit (their documented caveat).
  2. Reasoning *under the background theory*: state constraints (Phi_sc) and the
     mapping axioms (Phi_m), so an HL fluent unfolds to its LL definition.
  3. Initial-state evaluation: regress a goal to S0 and check it against the
     initial database (here, through the door program ``unlock; push``).
"""

from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, Const, ActionConst, SituationVar, ActionVar, S0
from sitkit.sitcalc.formulas import (
    SuppressedPredicateFluent, PredicateFluent, And, Or, Not, Eq,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom, SuccessorStateAxiom,
)
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.regression import regress_through_program
from sitkit.golog.programs import PrimAction, Seq
from sitkit.abstraction.mapping import RefinementMapping
from sitkit.smt.verifier import Verifier, mapping_axioms
from sitkit.io.printing import pp


obj = Sort("Object")
c, r, h, x = Var("c", obj), Var("r", obj), Var("h", obj), Var("x", obj)


def supp(name, *args):
    return SuppressedPredicateFluent(name, tuple(args))


def section(title):
    print("\n" + "=" * 70)
    print(title)
    print("=" * 70)


# --------------------------------------------------------------------------
# 1. Validity & collapsing a verbose condition
# --------------------------------------------------------------------------
section("1. Validity / equivalence over the suppressed fragment")
v0 = Verifier(BasicActionTheory("empty"))

print("  |= P(c) | ~P(c)            :", v0.is_valid(Or((supp("P", c), Not(supp("P", c))))))
print("  |= P(c)                    :", v0.is_valid(supp("P", c)))

verbose = Or((
    And((supp("HasRewardPlan", c), supp("Pm", c))),
    And((Not(supp("HasRewardPlan", c)), supp("Pm", c))),
))
print("\n  DPabs emits the verbose condition:")
print("   ", end="")
pp(verbose)
print("  which the verifier proves equivalent to  Pm(c):",
      v0.equivalent(verbose, supp("Pm", c)))


# --------------------------------------------------------------------------
# 2. Reasoning under the mapping axioms Phi_m
# --------------------------------------------------------------------------
section("2. Mapping axioms Phi_m: an HL fluent unfolds to its LL definition")
m = RefinementMapping()
m.map_fluent_to(
    "BookedHotelRoom", (c, r, h),
    And((supp("SelectedHotelRoom", c, r, h), supp("PaidHotelRoom", c, r, h))),
)
vm = Verifier(BasicActionTheory("travel"), m)

print("  Phi_m =")
for ax in mapping_axioms(m):
    print("   ", end="")
    pp(ax)

booked = supp("BookedHotelRoom", c, r, h)
defn = And((supp("SelectedHotelRoom", c, r, h), supp("PaidHotelRoom", c, r, h)))
print("\n  Phi_m |= BookedHotelRoom == Selected & Paid :", vm.equivalent(booked, defn))
print("  Phi_m |= BookedHotelRoom == Selected        :",
      vm.equivalent(booked, supp("SelectedHotelRoom", c, r, h)), "(expected False)")
cm = vm.equivalence_countermodel(booked, supp("SelectedHotelRoom", c, r, h))
print("  diagnostic countermodel:\n   ", cm)


# --------------------------------------------------------------------------
# 3. Initial-state evaluation through a program
# --------------------------------------------------------------------------
section("3. Initial-state evaluation (door: unlock; push opens the door)")
s, a = SituationVar("s"), ActionVar("a")
door1 = Const("door1", obj)

door = BasicActionTheory("door")
door.register_action(ActionSymbol("unlock", (obj,)))
door.register_action(ActionSymbol("push", (obj,)))
door.register_fluent(PredicateFluentSymbol("HasKey", (obj,)))
door.register_fluent(PredicateFluentSymbol("Unlocked", (obj,)))
door.register_fluent(PredicateFluentSymbol("Open", (obj,)))
door.add_initial_axiom(PredicateFluent("HasKey", (door1,), S0()))
door.add_initial_axiom(Not(PredicateFluent("Unlocked", (door1,), S0())))
door.add_initial_axiom(Not(PredicateFluent("Open", (door1,), S0())))
door.add_precondition_axiom(
    ActionPreconditionAxiom(ActionPattern("unlock", (x,)), s, PredicateFluent("HasKey", (x,), s)))
door.add_precondition_axiom(
    ActionPreconditionAxiom(ActionPattern("push", (x,)), s, PredicateFluent("Unlocked", (x,), s)))
door.add_successor_state_axiom(SuccessorStateAxiom(
    PredicateFluentPattern("Unlocked", (x,)), a, s,
    Or((Eq(a, ActionConst("unlock", (x,))), PredicateFluent("Unlocked", (x,), s)))))
door.add_successor_state_axiom(SuccessorStateAxiom(
    PredicateFluentPattern("Open", (x,)), a, s,
    Or((Eq(a, ActionConst("push", (x,))), PredicateFluent("Open", (x,), s)))))
door.add_successor_state_axiom(SuccessorStateAxiom(
    PredicateFluentPattern("HasKey", (x,)), a, s, PredicateFluent("HasKey", (x,), s)))

vd = Verifier(door)
print("  D |= HasKey(door1)@S0 :", vd.evaluate_initial(PredicateFluent("HasKey", (door1,), S0())))
print("  D |= Open(door1)@S0   :", vd.evaluate_initial(PredicateFluent("Open", (door1,), S0())),
      "(unknown initially)")

# Regress Open(door1) through 'unlock(door1); push(door1)' and evaluate it.
prog = Seq(PrimAction("unlock", (door1,)), PrimAction("push", (door1,)))
goal = regress_through_program(supp("Open", door1), prog, S0(), door)
from sitkit.sitcalc.situation_ops import suppress_situation
from sitkit.sitcalc.regression import regress_to_S0
reduced = suppress_situation(regress_to_S0(goal, door))
premises = [suppress_situation(ax) for ax in door.initial_axioms]
print("  D |= Open(door1) after unlock; push :", vd.entails(premises, reduced))
