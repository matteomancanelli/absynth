"""Shared post-pass: simplify every synthesized condition modulo the background.

The three abstraction operations (DPabs / AddHLfluents / DropLLfluents) emit
conditions pruned by Boolean simplification only, so they can be more verbose than
(but logically equivalent to) the paper's. Given a :class:`~sitkit.smt.verifier.Verifier`
built with the right background (``Phi_sc & Phi_m``), this pass rewrites every
precondition / effect / functional-effect / SSA / state-constraint of an assembled
theory through :meth:`Verifier.simplify_modulo`, collapsing them to the clean forms.

All conditions are *uniform in a situation* (explicit ``situation`` argument on the
fluents), so each is suppressed before simplification and restored afterwards.
:meth:`Verifier.simplify_modulo` is equivalence-guarded, so the pass is always sound.
"""

from __future__ import annotations

from sitkit.sitcalc.terms import SituationVar
from sitkit.sitcalc.formulas import Formula, Bottom
from sitkit.sitcalc.axioms import (
    ActionPreconditionAxiom, SuccessorStateAxiom, EffectAxiom,
    FunctionalSuccessorStateAxiom, FunctionalEffectAxiom,
)
from sitkit.sitcalc.situation_ops import suppress_situation, restore_situation
from sitkit.sitcalc.theory import BasicActionTheory


def simplify_conditions_in_place(
    result: BasicActionTheory, verifier, situation: SituationVar,
) -> BasicActionTheory:
    """Rewrite every condition of ``result`` via ``verifier.simplify_modulo`` (in
    place). ``situation`` is the situation variable the state constraints are
    uniform in (axioms carry their own ``situation``)."""
    def clean(formula: Formula, sit: SituationVar) -> Formula:
        return restore_situation(verifier.simplify_modulo(suppress_situation(formula)), sit)

    for name, ax in list(result.precondition_axioms.items()):
        result.precondition_axioms[name] = ActionPreconditionAxiom(
            ax.action, ax.situation, clean(ax.rhs, ax.situation))

    # State constraints need care: the verifier's background *is* Phi_sc & Phi_m,
    # so a constraint would be simplified against a background that already
    # contains it -- it would trivially entail itself and collapse to True,
    # silently dropping it from the theory (and, e.g., breaking a later
    # Markovianity check that relied on it). Simplify each constraint modulo the
    # *other* constraints plus Phi_m only (leave-one-out).
    from sitkit.smt.verifier import mapping_axioms
    phi_m = mapping_axioms(verifier.mapping) if verifier.mapping is not None else []
    saved_background = verifier.background
    scs = list(result.state_constraints)
    try:
        cleaned = []
        for i, sc in enumerate(scs):
            others = [suppress_situation(o) for j, o in enumerate(scs) if j != i]
            verifier.background = others + phi_m
            cleaned.append(clean(sc, situation))
        result.state_constraints[:] = cleaned
    finally:
        verifier.background = saved_background

    # An effect axiom whose condition the background refutes says nothing (its
    # disjunct in the derived SSA is `a = A(x) & false`), so drop it rather than
    # keep a `(false) -> F(...)` axiom around. This is the drop-if-False of the
    # synthesis operations, re-run now that the SMT pass can see conditions that
    # are unsatisfiable modulo the background but not Boolean-trivially so.
    result.effect_axioms[:] = [
        e for e in (
            EffectAxiom(e.positive, e.action, e.fluent, e.situation, clean(e.condition, e.situation))
            for e in result.effect_axioms
        )
        if not isinstance(e.condition, Bottom)
    ]
    result.functional_effect_axioms[:] = [
        e for e in (
            FunctionalEffectAxiom(e.action, e.fluent, e.situation,
                                  clean(e.condition, e.situation), e.value)
            for e in result.functional_effect_axioms
        )
        if not isinstance(e.condition, Bottom)
    ]

    for name, ax in list(result.successor_state_axioms.items()):
        result.successor_state_axioms[name] = SuccessorStateAxiom(
            ax.fluent, ax.action, ax.situation, clean(ax.rhs, ax.situation))
    for name, ax in list(result.functional_ssas.items()):
        result.functional_ssas[name] = FunctionalSuccessorStateAxiom(
            ax.fluent, ax.action, ax.situation, clean(ax.rhs, ax.situation))

    return result
