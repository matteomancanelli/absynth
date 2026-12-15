"""Parameter-independence check for determinized nondeterministic programs.

Paper, section "Abstraction of Nondeterministic Programs".

When a HL action is mapped to a *nondeterministic* iteration-free Golog program,
:func:`~sitkit.golog.determinize.determinize` turns it into a deterministic
program ``a^d(x, y, z)`` with extra *resolution parameters* ``y`` (from picks) and
``z`` (from choices). Running ``DPabs`` on that program yields effect axioms for
``a^d`` whose conditions may mention ``y``/``z``.

Before we can *suppress* those parameters (``SuppressParams``) and recover a
plain HL action ``a(x)``, we must check that different bindings of ``y``/``z``
cannot lead to different HL states -- i.e. the action is deterministic wrt the HL
fluents. Thm 7 states this SameHLState property as a *necessary* condition
for a sound BAT abstraction; Thm 9 gives the operational *sufficient* condition that gates
``SuppressParams``, by requiring the effect-axiom conditions to be
parameter-independent:

    Phi_sc |= /\\_{F in F^h}
        forall y,z,y',z'. phi^+_{a^d,F}(u,x,y,z) == phi^+_{a^d,F}(u,x,y',z')
      & forall y,z,y',z'. phi^-_{a^d,F}(u,x,y,z) == phi^-_{a^d,F}(u,x,y',z')

This module mechanizes that check. The encoder maps free object/numeric variables
to fresh constants, so ``Verifier.equivalent(phi(...,y,z), phi(...,y',z'))`` is
exactly ``forall u,x,y,z,y',z'. phi(u,x,y,z) == phi(u,x,y',z')`` under ``Phi_sc``
-- the theorem's antecedent, for free. ``suppress_params`` runs the check without
a mapping, so the background is exactly ``Phi_sc``; as in every check, the
encoder also makes the object constants pairwise distinct (the unique-name part
of ``D_coa``, which holds in every model of the BAT). On failure the solver's model is a binding
of the resolution parameters under which the effect on some fluent differs, which
is precisely the guidance the engineer needs (and points to state abstraction as
the remedy).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Sequence

import z3

from sitkit.sitcalc.terms import Var, SituationVar, ActionVar
from sitkit.sitcalc.formulas import Formula, And, Eq, Exists
from sitkit.sitcalc.axioms import (
    ActionPattern, ActionPreconditionAxiom, EffectAxiom, SuccessorStateAxiom,
    FunctionalEffectAxiom, FunctionalSuccessorStateAxiom,
)
from sitkit.sitcalc.symbols import ActionSymbol
from sitkit.sitcalc.substitution import (
    Subst, subst_formula, subst_term, fresh_var_like, free_object_vars,
    free_object_vars_term,
)
from sitkit.sitcalc.situation_ops import suppress_situation
from sitkit.sitcalc.simplification import simplify
from sitkit.sitcalc.ssa import gen_reiter_ssas, gen_functional_reiter_ssas
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import (
    _fluent_pattern, _functional_fluent_pattern,
    _normalize_effect_situation, _normalize_functional_effect_situation,
)
from sitkit.smt.verifier import Verifier

# Canonical action/situation variables for the re-derived axioms.
_SIT = SituationVar("s")
_ACT = ActionVar("a")


@dataclass(frozen=True)
class ParamDependence:
    """A witness that ``a^d``'s effect on ``fluent`` depends on the resolution
    parameters: two parameter bindings (in ``model``) under which the effect
    condition differs. ``polarity`` is ``"+"`` / ``"-"`` for a predicate fluent's
    positive/negative effect, or ``"="`` for a functional fluent's value."""
    fluent: str
    polarity: str
    model: z3.ModelRef

    def __str__(self) -> str:
        kind = {"+": "positive effect", "-": "negative effect",
                "=": "value"}.get(self.polarity, self.polarity)
        return (f"resolution parameters affect the {kind} on {self.fluent}; "
                f"countermodel: {self.model}")


class ParamDependenceError(Exception):
    """Raised when the resolution parameters are *not* independent -- the effect
    on some fluent differs across bindings, so the parameters cannot be
    suppressed (mirrors ``DropFluentError`` in ``drop_ll_fluents``)."""

    def __init__(self, dependence: ParamDependence):
        self.dependence = dependence
        super().__init__(str(dependence))


def _rename_apart(params: Sequence[Var], avoid) -> Subst:
    """A substitution renaming each of ``params`` to a fresh variable of the same
    sort, disjoint from ``params`` and from every name in ``avoid``."""
    used = set(avoid) | set(params)
    renaming: Subst = {}
    for p in params:
        fresh = fresh_var_like(p, used)
        used.add(fresh)
        renaming[p] = fresh
    return renaming


def param_dependence_countermodel(
    theory: BasicActionTheory,
    action_name: str,
    resolution_params: Sequence[Var],
    mapping: Optional[RefinementMapping] = None,
) -> Optional[ParamDependence]:
    """The first :class:`ParamDependence` witnessing that ``action_name``'s effect
    axioms depend on ``resolution_params`` (PIndep violated), or
    ``None`` if the parameters are independent.

    The check is under ``Phi_sc`` (state constraints); if a ``mapping`` is given,
    ``Phi_m`` is added too. In the nondeterministic-program flow the fluents map to themselves, so
    ``Phi_m`` is empty and ``mapping`` may be omitted."""
    params = tuple(resolution_params)
    if not params:
        return None

    verifier = Verifier(theory, mapping)

    # Predicate effect axioms: the condition phi^+/phi^- must be independent.
    for eff in theory.effect_axioms:
        if eff.action.name != action_name:
            continue
        condition = suppress_situation(eff.condition)
        dep = _dependence(verifier, condition, params,
                          eff.fluent.name, "+" if eff.positive else "-")
        if dep is not None:
            return dep

    # Functional effect axioms: the effect on the new value must be independent.
    # The effect is captured by ``condition & v = value`` for a fresh value
    # variable ``v`` -- two bindings must license the same (state, new-value) pairs.
    for feff in theory.functional_effect_axioms:
        if feff.action.name != action_name:
            continue
        reserved = (free_object_vars(feff.condition) | free_object_vars_term(feff.value)
                    | set(params))
        value_var = fresh_var_like(Var("v", feff.fluent.result_sort), reserved)
        effect = suppress_situation(And((feff.condition, Eq(value_var, feff.value))))
        dep = _dependence(verifier, effect, params, feff.fluent.name, "=")
        if dep is not None:
            return dep

    return None


def _dependence(
    verifier: Verifier,
    formula: Formula,
    params: Sequence[Var],
    fluent: str,
    polarity: str,
) -> Optional[ParamDependence]:
    """If ``formula`` (an effect condition, situation-suppressed) is not invariant
    under renaming ``params`` apart, a :class:`ParamDependence`; else ``None``."""
    renaming = _rename_apart(params, free_object_vars(formula))
    renamed = subst_formula(formula, renaming)
    if verifier.equivalent(formula, renamed):
        return None
    model = verifier.equivalence_countermodel(formula, renamed)
    return ParamDependence(fluent, polarity, model)


def params_independent(
    theory: BasicActionTheory,
    action_name: str,
    resolution_params: Sequence[Var],
    mapping: Optional[RefinementMapping] = None,
) -> bool:
    """``True`` iff ``action_name``'s effect axioms are independent of
    ``resolution_params`` under ``Phi_sc`` (PIndep, Thm 9). This is the
    operational form of Thm 7's SameHLState property for the determinized
    action, and is what ``SuppressParams`` is gated on."""
    return param_dependence_countermodel(
        theory, action_name, resolution_params, mapping) is None


# ---------------------------------------------------------------------------
# SuppressParams: drop the resolution parameters
# ---------------------------------------------------------------------------

def _exists_free(params: Sequence[Var], formula: Formula) -> Formula:
    """``exists params. formula``, quantifying only the ``params`` that actually
    occur free (a vacuous binder is dropped rather than left to clutter)."""
    free = free_object_vars(formula)
    qvars = tuple(p for p in params if p in free)
    return Exists(qvars, formula) if qvars else formula


def _suppress_effect(
    eff: EffectAxiom, hl_action: ActionPattern,
    resolution_params: Sequence[Var], situation: SituationVar,
) -> EffectAxiom:
    """``phi^+/-_{a^d,F}(u,x,y,z)  ~>  exists y,z. phi^+/-(u,x,y,z)`` for ``a(x)``."""
    condition = eff.condition
    if eff.situation != situation:
        condition = subst_formula(condition, {eff.situation: situation})
    return EffectAxiom(
        eff.positive, hl_action, eff.fluent, situation,
        _exists_free(resolution_params, condition),
    )


def _suppress_functional_effect(
    feff: FunctionalEffectAxiom, hl_action: ActionPattern,
    resolution_params: Sequence[Var], situation: SituationVar,
) -> FunctionalEffectAxiom:
    """Suppress the parameters of a functional effect ``cond -> f(u,do)=value``.

    Because ``value`` may itself mention ``y,z`` (the independence check has
    verified it does not depend on them), the value is folded into the condition
    as ``y = value`` and the emitted axiom's value becomes the result variable
    ``y``: ``(exists y,z. cond & y = value) -> f(u, do(a(x), s)) = y``. The
    functional SSA then reads ``y`` as the caused new value, exactly as for a
    genuinely functional effect."""
    condition, value = feff.condition, feff.value
    if feff.situation != situation:
        condition = subst_formula(condition, {feff.situation: situation})
        value = subst_term(value, {feff.situation: situation})
    y = feff.fluent.result_var
    if value == y:
        # DPabs form: the value is already the result variable ``y`` (the
        # condition relates it to the old value), so just close the condition.
        new_condition = _exists_free(resolution_params, condition)
    else:
        # General form: the value may mention ``y,z`` (the independence check has
        # verified it does not *depend* on them), so fold ``y = value`` into the
        # condition and quantify them together.
        folded = And((condition, Eq(y, value)))
        free = free_object_vars(condition) | free_object_vars_term(value)
        qvars = tuple(p for p in resolution_params if p in free)
        new_condition = Exists(qvars, folded) if qvars else folded
    return FunctionalEffectAxiom(hl_action, feff.fluent, situation, new_condition, value=y)


def suppress_params(
    theory: BasicActionTheory,
    hl_action: ActionPattern,
    det_action: str,
    resolution_params: Sequence[Var],
    name: Optional[str] = None,
    simplify_conditions: bool = False,
    situation: SituationVar = _SIT,
    action_var: ActionVar = _ACT,
) -> BasicActionTheory:
    """``SuppressParams(a(x), a^d(x,y,z), D)`` (Thm 9).

    Replace the determinized action ``det_action`` (``a^d(x,y,z)``) by the HL
    action ``hl_action`` (``a(x)``), suppressing the resolution parameters ``y,z``:
    the precondition and every effect condition of ``a^d`` are existentially
    closed over ``resolution_params``. All other actions and fluents are kept, and
    successor state axioms are re-derived by the usual (Reiter) method.

    Gated on the parameter-independence check (PIndep): raises
    :class:`ParamDependenceError` (carrying a countermodel) when some effect on a
    fluent depends on the resolution parameters, mirroring ``DropFluentError``.

    With ``simplify_conditions=True`` every emitted condition is collapsed to a
    clean form via :meth:`Verifier.simplify_modulo` (under ``Phi_sc``)."""
    if det_action not in theory.actions:
        raise ValueError(f"Action {det_action!r} is not in the theory.")
    resolution_params = tuple(resolution_params)

    # Gate: the resolution parameters must be independent (PIndep).
    dependence = param_dependence_countermodel(theory, det_action, resolution_params)
    if dependence is not None:
        raise ParamDependenceError(dependence)

    result = BasicActionTheory(name or f"{theory.name}^h")

    # Fluents (predicate and functional) are unchanged.
    for fsym in theory.fluents.values():
        result.register_fluent(fsym)
    for ffsym in theory.functional_fluents.values():
        result.register_functional_fluent(ffsym)

    # Action signature: keep all actions except a^d; add a(x).
    kept_actions = [a for a in theory.actions if a != det_action]
    for aname in kept_actions:
        result.register_action(theory.actions[aname])
    result.register_action(
        ActionSymbol(hl_action.name, tuple(p.sort for p in hl_action.params)))

    # Initial theory and state constraints are unchanged.
    for ax in theory.initial_axioms:
        result.add_initial_axiom(ax)
    for sc in theory.state_constraints:
        result.add_state_constraint(sc)

    # Precondition axioms: keep the others; a(x) gets exists y,z. phi^Poss_{a^d}.
    for aname in kept_actions:
        if aname in theory.precondition_axioms:
            result.add_precondition_axiom(theory.precondition_axioms[aname])
    if det_action in theory.precondition_axioms:
        pre = theory.precondition_axioms[det_action]
        rhs = pre.rhs
        if pre.situation != situation:
            rhs = subst_formula(rhs, {pre.situation: situation})
        result.add_precondition_axiom(ActionPreconditionAxiom(
            hl_action, situation, simplify(_exists_free(resolution_params, rhs))))

    # Effect axioms: keep the others; a^d's are suppressed onto a(x).
    effect_axioms = [
        _suppress_effect(eff, hl_action, resolution_params, situation)
        if eff.action.name == det_action
        else _normalize_effect_situation(eff, situation)
        for eff in theory.effect_axioms
    ]
    for eff in effect_axioms:
        result.add_effect_axiom(eff)

    functional_effects = [
        _suppress_functional_effect(eff, hl_action, resolution_params, situation)
        if eff.action.name == det_action
        else _normalize_functional_effect_situation(eff, situation)
        for eff in theory.functional_effect_axioms
    ]
    for eff in functional_effects:
        result.add_functional_effect_axiom(eff)

    # Successor state axioms via the usual (Reiter) method over all fluents.
    fluent_patterns = tuple(_fluent_pattern(f) for f in theory.fluents.values())
    for ssa in gen_reiter_ssas(fluent_patterns, tuple(effect_axioms), action_var, situation):
        result.add_successor_state_axiom(
            SuccessorStateAxiom(ssa.fluent, ssa.action, ssa.situation, simplify(ssa.rhs)))

    ff_patterns = tuple(_functional_fluent_pattern(f) for f in theory.functional_fluents.values())
    for ssa in gen_functional_reiter_ssas(ff_patterns, tuple(functional_effects), action_var, situation):
        result.add_functional_successor_state_axiom(
            FunctionalSuccessorStateAxiom(ssa.fluent, ssa.action, ssa.situation, simplify(ssa.rhs)))

    if simplify_conditions:
        from absynth.simplify_pass import simplify_conditions_in_place
        simplify_conditions_in_place(result, Verifier(result), situation)

    return result
