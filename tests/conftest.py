import pytest

from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.terms import Sort, Var, Const, SituationVar, ActionVar, ActionConst, DoTerm, S0
from sitkit.sitcalc.formulas import PredicateFluent, Or, Eq
from sitkit.sitcalc.axioms import (
    ActionPattern,
    PredicateFluentPattern,
    ActionPreconditionAxiom,
    SuccessorStateAxiom,
)
from sitkit.sitcalc.theory import BasicActionTheory


OBJ = Sort("Object")


@pytest.fixture
def obj():
    return OBJ


@pytest.fixture
def door_theory():
    """The running 'door' example BAT (unlock / push; HasKey, Unlocked, Open)."""
    x = Var("x", OBJ)
    s = SituationVar("s")
    a = ActionVar("a")

    th = BasicActionTheory("door")
    th.register_action(ActionSymbol("unlock", (OBJ,)))
    th.register_action(ActionSymbol("push", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("HasKey", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("Unlocked", (OBJ,)))
    th.register_fluent(PredicateFluentSymbol("Open", (OBJ,)))

    door1 = Const("door1", OBJ)
    th.add_initial_axiom(PredicateFluent("HasKey", (door1,), S0()))

    th.add_precondition_axiom(
        ActionPreconditionAxiom(ActionPattern("unlock", (x,)), s, PredicateFluent("HasKey", (x,), s))
    )
    th.add_precondition_axiom(
        ActionPreconditionAxiom(ActionPattern("push", (x,)), s, PredicateFluent("Unlocked", (x,), s))
    )

    th.add_successor_state_axiom(
        SuccessorStateAxiom(
            PredicateFluentPattern("Unlocked", (x,)),
            a, s,
            Or((Eq(a, ActionConst("unlock", (x,))), PredicateFluent("Unlocked", (x,), s))),
        )
    )
    th.add_successor_state_axiom(
        SuccessorStateAxiom(
            PredicateFluentPattern("Open", (x,)),
            a, s,
            Or((Eq(a, ActionConst("push", (x,))), PredicateFluent("Open", (x,), s))),
        )
    )
    th.add_successor_state_axiom(
        SuccessorStateAxiom(
            PredicateFluentPattern("HasKey", (x,)),
            a, s,
            PredicateFluent("HasKey", (x,), s),
        )
    )
    return th
