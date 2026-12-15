"""DPabs: deterministic-program action abstraction (paper, Thm 4).

Introduce new HL atomic actions ``A+`` -- each mapped by the refinement mapping
to a deterministic, iteration-free Golog program over the LL theory -- and drop a
set ``A-`` of LL actions. The set of fluents is unchanged. For each new action
``a(x)`` with ``m(a(x)) = delta_a(x)`` we synthesize, by existentially-extended
regression ``R[., .]``:

  * its precondition           ``Poss(a(x), s) == R[True, delta_a(x)]``;
  * positive effect conditions ``phi+_{a,F} == ~F(y,s) & R[F(y,s), delta_a(x)]``;
  * negative effect conditions ``phi-_{a,F} ==  F(y,s) & R[~F(y,s), delta_a(x)]``,
    dropping any condition that simplifies to ``False``.

Successor state axioms are then derived from the resulting effect axioms by the
usual (Reiter) method. The initial theory, the state constraints, and the LL
precondition/effect axioms of the kept actions are carried over unchanged. By
Thm 4 the result is a sound and complete abstraction of the LL theory wrt ``m``.

Per the paper, a fluent that does not appear in the effect axioms of any LL
action occurring in ``delta_a(x)`` is unaffected, so we only attempt to
synthesize effects for the fluents those actions touch.

Caveat: conditions are synthesized by regression and pruned by *Boolean*
simplification only. A condition that is unsatisfiable / valid only modulo the
LL action-precondition and state-constraint theory is not collapsed here -- that
needs the SMT layer. So a kept condition may be more verbose than (but
logically equivalent to) the hand-written axiom in the paper.
"""

from __future__ import annotations

from typing import Dict, Iterable, Set, Tuple

from sitkit.sitcalc.terms import (
    Var, SituationVar, ActionVar,
    FunctionalFluentTerm, SuppressedFunctionalFluent,
)
from sitkit.sitcalc.formulas import (
    Top, Bottom, Not, And, Eq, SuppressedPredicateFluent, PredicateFluent,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom,
    SuccessorStateAxiom, EffectAxiom,
    FunctionalFluentPattern, FunctionalSuccessorStateAxiom, FunctionalEffectAxiom,
)
from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol, FunctionalFluentSymbol
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.simplification import simplify
from sitkit.sitcalc.substitution import subst_formula, subst_term
from sitkit.sitcalc.ssa import gen_reiter_ssas, gen_functional_reiter_ssas
from sitkit.sitcalc.regression import regress_through_program
from sitkit.golog.programs import Program, PrimAction
from sitkit.golog.traversal import immediate_subprograms
from sitkit.abstraction.mapping import RefinementMapping

# Canonical action/situation variables for the synthesized axioms.
_SIT = SituationVar("s")
_ACT = ActionVar("a")


# ---------------------------------------------------------------------------
# Program inspection
# ---------------------------------------------------------------------------

def primitive_action_names(program: Program) -> Set[str]:
    """The names of all primitive actions occurring in ``program``."""
    names: Set[str] = set()
    if isinstance(program, PrimAction):
        names.add(program.name)
    for sub in immediate_subprograms(program):
        names |= primitive_action_names(sub)
    return names


def affected_fluents(
    theory: BasicActionTheory, action_names: Set[str]
) -> Dict[str, PredicateFluentPattern]:
    """Fluents that some LL effect axiom for an action in ``action_names``
    affects, keyed by fluent name -> a representative head (whose parameters we
    reuse as the fluent's ``y`` in ``R[F(y,s), delta]``)."""
    out: Dict[str, PredicateFluentPattern] = {}
    for eff in theory.effect_axioms:
        if eff.action.name in action_names and eff.fluent.name not in out:
            out[eff.fluent.name] = eff.fluent
    return out


def affected_functional_fluents(
    theory: BasicActionTheory, action_names: Set[str]
) -> Dict[str, FunctionalFluentPattern]:
    """Functional fluents that some LL functional effect axiom for an action in
    ``action_names`` affects, keyed by name -> a representative head."""
    out: Dict[str, FunctionalFluentPattern] = {}
    for eff in theory.functional_effect_axioms:
        if eff.action.name in action_names and eff.fluent.name not in out:
            out[eff.fluent.name] = eff.fluent
    return out


# ---------------------------------------------------------------------------
# Per-action synthesis
# ---------------------------------------------------------------------------

def synthesize_precondition(
    action: ActionPattern,
    program: Program,
    theory: BasicActionTheory,
    situation: SituationVar = _SIT,
) -> ActionPreconditionAxiom:
    """``Poss(a(x), s) == R[True, delta_a(x)]``."""
    rhs = regress_through_program(Top(), program, situation, theory)
    return ActionPreconditionAxiom(action=action, situation=situation, rhs=simplify(rhs))


def synthesize_effects(
    action: ActionPattern,
    program: Program,
    theory: BasicActionTheory,
    situation: SituationVar = _SIT,
) -> Tuple[EffectAxiom, ...]:
    """Effect axioms ``Eff(a(x), delta_a(x), D_l)`` for the new action.

    For every fluent the program can affect, the positive effect condition is
    ``~F(y,s) & R[F(y,s), delta]`` and the negative one is
    ``F(y,s) & R[~F(y,s), delta]``; a condition that simplifies to ``False`` is
    dropped (the action cannot make ``F`` change that way)."""
    names = primitive_action_names(program)
    effects = []
    for fname, head in affected_fluents(theory, names).items():
        goal = SuppressedPredicateFluent(fname, head.params)
        current = PredicateFluent(fname, head.params, situation)

        positive = simplify(And((
            Not(current),
            regress_through_program(goal, program, situation, theory),
        )))
        if not isinstance(positive, Bottom):
            effects.append(EffectAxiom(True, action, head, situation, positive))

        negative = simplify(And((
            current,
            regress_through_program(Not(goal), program, situation, theory),
        )))
        if not isinstance(negative, Bottom):
            effects.append(EffectAxiom(False, action, head, situation, negative))

    return tuple(effects)


def synthesize_functional_effects(
    action: ActionPattern,
    program: Program,
    theory: BasicActionTheory,
    situation: SituationVar = _SIT,
) -> Tuple[FunctionalEffectAxiom, ...]:
    """Functional effect axioms for the new action.

    For every functional fluent ``f`` the program can affect, the *changed-value*
    condition is ``f(y, s) != v & R[f(y) = v, delta]`` (the ``f(y,s) != v``
    conjunct removes the unchanged/inertia case, leaving only genuinely caused
    new values, just as the predicate scheme's ``~F(y,s)`` does). The emitted
    axiom is ``phi(y, v, s) -> f(y, do(a, s)) = v`` with ``value = v`` the result
    variable; a condition that simplifies to ``False`` is dropped."""
    names = primitive_action_names(program)
    effects = []
    for fname, head in affected_functional_fluents(theory, names).items():
        v = head.result_var
        rs = head.result_sort
        goal = Eq(SuppressedFunctionalFluent(fname, head.params, rs), v)
        current = Eq(FunctionalFluentTerm(fname, head.params, situation, rs), v)

        condition = simplify(And((
            Not(current),
            regress_through_program(goal, program, situation, theory),
        )))
        if not isinstance(condition, Bottom):
            effects.append(FunctionalEffectAxiom(action, head, situation, condition, value=v))

    return tuple(effects)


# ---------------------------------------------------------------------------
# Assembling the abstract theory
# ---------------------------------------------------------------------------

def _fluent_pattern(symbol: PredicateFluentSymbol) -> PredicateFluentPattern:
    params = tuple(Var(f"x{i + 1}", sort) for i, sort in enumerate(symbol.arg_sorts))
    return PredicateFluentPattern(symbol.name, params)


def _normalize_effect_situation(eff: EffectAxiom, situation: SituationVar) -> EffectAxiom:
    """Rename a kept LL effect axiom's situation variable to the canonical one so
    that, for any fluent, all effects feeding SSA synthesis agree on ``s``."""
    if eff.situation == situation:
        return eff
    condition = subst_formula(eff.condition, {eff.situation: situation})
    return EffectAxiom(eff.positive, eff.action, eff.fluent, situation, condition)


def _normalize_functional_effect_situation(
    eff: FunctionalEffectAxiom, situation: SituationVar
) -> FunctionalEffectAxiom:
    if eff.situation == situation:
        return eff
    sigma = {eff.situation: situation}
    return FunctionalEffectAxiom(
        eff.action, eff.fluent, situation,
        subst_formula(eff.condition, sigma), subst_term(eff.value, sigma),
    )


def _functional_fluent_pattern(symbol: FunctionalFluentSymbol) -> FunctionalFluentPattern:
    params = tuple(Var(f"x{i + 1}", sort) for i, sort in enumerate(symbol.arg_sorts))
    return FunctionalFluentPattern(symbol.name, params, Var("y", symbol.result_sort), symbol.result_sort)


def dpabs(
    theory: BasicActionTheory,
    mapping: RefinementMapping,
    new_actions: Iterable[str],
    dropped_actions: Iterable[str],
    name: str | None = None,
    simplify_conditions: bool = False,
    situation: SituationVar = _SIT,
    action_var: ActionVar = _ACT,
) -> BasicActionTheory:
    """Build the HL theory ``DPabs(A+, A-, A^l, D_l, m)`` (Thm 4).

    ``new_actions`` (= ``A+``) must be mapped to deterministic, iteration-free
    Golog programs in ``mapping``; ``dropped_actions`` (= ``A-``) are LL actions
    removed from the HL signature. Fluents are unchanged.

    With ``simplify_conditions=True`` every emitted condition is run through
    :meth:`Verifier.simplify_modulo` (under ``Phi_sc & Phi_m``), collapsing the
    verbose-but-correct conditions to the clean forms the paper writes by hand.
    Off by default so the synthesized axioms stay byte-for-byte as derived.
    """
    new_actions = list(new_actions)
    dropped = set(dropped_actions)
    kept_actions = [a for a in theory.actions if a not in dropped]

    result = BasicActionTheory(name or f"{theory.name}^h")

    # Fluents are unchanged (predicate and functional).
    for fsym in theory.fluents.values():
        result.register_fluent(fsym)
    for ffsym in theory.functional_fluents.values():
        result.register_functional_fluent(ffsym)

    # Action signature: kept LL actions + new HL actions.
    for aname in kept_actions:
        result.register_action(theory.actions[aname])
    for aname in new_actions:
        params = mapping.actions[aname].params
        result.register_action(ActionSymbol(aname, tuple(p.sort for p in params)))

    # Initial theory and state constraints are unchanged.
    for ax in theory.initial_axioms:
        result.add_initial_axiom(ax)
    for sc in theory.state_constraints:
        result.add_state_constraint(sc)

    # Precondition axioms: kept LL keep theirs; new ones via R[True, delta].
    for aname in kept_actions:
        if aname in theory.precondition_axioms:
            result.add_precondition_axiom(theory.precondition_axioms[aname])
    new_patterns: Dict[str, Tuple[ActionPattern, Program]] = {}
    for aname in new_actions:
        entry = mapping.actions[aname]
        pattern = ActionPattern(aname, entry.params)
        new_patterns[aname] = (pattern, entry.program)
        result.add_precondition_axiom(
            synthesize_precondition(pattern, entry.program, theory, situation)
        )

    # Effect axioms: kept LL keep theirs; new ones synthesized by regression.
    effect_axioms = [
        _normalize_effect_situation(eff, situation)
        for eff in theory.effect_axioms
        if eff.action.name in kept_actions
    ]
    for aname in new_actions:
        pattern, program = new_patterns[aname]
        effect_axioms.extend(synthesize_effects(pattern, program, theory, situation))
    for eff in effect_axioms:
        result.add_effect_axiom(eff)

    # Functional effect axioms: kept LL keep theirs; new ones synthesized.
    functional_effects = [
        _normalize_functional_effect_situation(eff, situation)
        for eff in theory.functional_effect_axioms
        if eff.action.name in kept_actions
    ]
    for aname in new_actions:
        pattern, program = new_patterns[aname]
        functional_effects.extend(synthesize_functional_effects(pattern, program, theory, situation))
    for eff in functional_effects:
        result.add_functional_effect_axiom(eff)

    # Successor state axioms via the usual (Reiter) method over all fluents.
    fluent_patterns = tuple(_fluent_pattern(f) for f in theory.fluents.values())
    for ssa in gen_reiter_ssas(fluent_patterns, tuple(effect_axioms), action_var, situation):
        result.add_successor_state_axiom(
            SuccessorStateAxiom(ssa.fluent, ssa.action, ssa.situation, simplify(ssa.rhs))
        )

    ff_patterns = tuple(_functional_fluent_pattern(f) for f in theory.functional_fluents.values())
    for ssa in gen_functional_reiter_ssas(ff_patterns, tuple(functional_effects), action_var, situation):
        result.add_functional_successor_state_axiom(
            FunctionalSuccessorStateAxiom(ssa.fluent, ssa.action, ssa.situation, simplify(ssa.rhs))
        )

    if simplify_conditions:
        from sitkit.smt.verifier import Verifier
        from absynth.simplify_pass import simplify_conditions_in_place
        simplify_conditions_in_place(result, Verifier(result, mapping), situation)

    return result
