"""AddHLfluents: state/predicate fluent abstraction (paper, Thm 5).

Introduce a set ``F+`` of new HL fluents -- each mapped by the refinement mapping
to an LL state formula ``m(F(x)) = phi(x)`` -- while leaving the action signature
unchanged (``A^h = A^l``). This is the structural dual of :mod:`dpabs`: there we
regress fluents through *programs* to synthesize new actions; here we regress each
new fluent's *defining formula* ``m(F(y))`` through each (single, primitive) LL
action ``A(x)`` to synthesize the new fluent's effect axioms. For every action
``A(x)`` and new fluent ``F(y)`` we form, by existentially-extended regression
``R[., .]`` over the LL theory:

  * positive effect condition ``phi+_{A,F} == ~m(F(y))[s] & R[m(F(y)), A(x)]``;
  * negative effect condition ``phi-_{A,F} ==  m(F(y))[s] & R[~m(F(y)), A(x)]``,
    dropping any condition that simplifies to ``False`` (the action cannot make
    ``F`` change that way).

The HL theory is then assembled (Thm 5):

  * initial axioms ``D^l_{S0}`` plus ``F(x, S0) == m(F(x))[S0]`` for each new ``F``;
  * precondition axioms, state constraints, and the LL fluents' own effect axioms
    are carried over unchanged;
  * successor state axioms are (re)derived from the full effect-axiom set by the
    usual (Reiter) method over the extended fluent set ``F^h = F^l u F+``.

By Thm 5 the result is a sound and complete abstraction of the LL theory wrt ``m``.

Variable sharing matters and is the engineer's to control: an action parameter
and a new fluent's parameter are linked iff they are the *same* variable. Using
the same names (as in the paper's ``c, r, h``) shares them; distinct names keep
them independent (and the surviving equalities make the synthesized axiom
correct but more verbose). The action's canonical parameters are taken from its
precondition axiom so this sharing lines up with the rest of the theory.

Caveat (as in :mod:`dpabs`): conditions are pruned by *Boolean* simplification
only. ``R`` always conjoins ``Poss(A, s)`` (Luo et al. 2020, Def. 20; paper, Def 10), and a condition
that is unsatisfiable / valid only modulo the LL precondition and state-constraint
theory is not collapsed here -- that needs the SMT layer. So a kept
condition may be more verbose than (but logically equivalent to) the paper's.
"""

from __future__ import annotations

from typing import Iterable, Tuple

from sitkit.sitcalc.terms import Var, SituationVar, ActionVar, S0
from sitkit.sitcalc.formulas import (
    Formula, Bottom, Not, And, Iff, Forall, PredicateFluent,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, SuccessorStateAxiom, EffectAxiom,
    FunctionalFluentPattern, FunctionalSuccessorStateAxiom, FunctionalEffectAxiom,
)
from sitkit.sitcalc.symbols import PredicateFluentSymbol, FunctionalFluentSymbol
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.simplification import simplify
from sitkit.sitcalc.substitution import subst_formula, subst_term
from sitkit.sitcalc.situation_ops import restore_situation
from sitkit.sitcalc.ssa import gen_reiter_ssas, gen_functional_reiter_ssas
from sitkit.sitcalc.regression import regress_through_program
from sitkit.golog.programs import PrimAction
from sitkit.abstraction.mapping import RefinementMapping

# Canonical action/situation variables for the synthesized axioms.
_SIT = SituationVar("s")
_ACT = ActionVar("a")


# ---------------------------------------------------------------------------
# Signature helpers
# ---------------------------------------------------------------------------

def _action_pattern(theory: BasicActionTheory, name: str) -> ActionPattern:
    """The canonical head ``A(x)`` of an action: its precondition axiom's
    parameters if it has one (so the variables agree with the rest of the
    theory), otherwise fresh parameters from the action symbol's sorts."""
    pre = theory.precondition_axioms.get(name)
    if pre is not None:
        return pre.action
    symbol = theory.actions[name]
    params = tuple(Var(f"x{i + 1}", srt) for i, srt in enumerate(symbol.arg_sorts))
    return ActionPattern(name, params)


def _fluent_pattern(symbol: PredicateFluentSymbol) -> PredicateFluentPattern:
    params = tuple(Var(f"x{i + 1}", sort) for i, sort in enumerate(symbol.arg_sorts))
    return PredicateFluentPattern(symbol.name, params)


def _functional_fluent_pattern(symbol: FunctionalFluentSymbol) -> FunctionalFluentPattern:
    params = tuple(Var(f"x{i + 1}", sort) for i, sort in enumerate(symbol.arg_sorts))
    return FunctionalFluentPattern(symbol.name, params, Var("y", symbol.result_sort), symbol.result_sort)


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


# ---------------------------------------------------------------------------
# Per-(action, fluent) synthesis  --  EffOn(A(x), F(y), D_l)
# ---------------------------------------------------------------------------

def synthesize_fluent_effects(
    action: ActionPattern,
    fluent: PredicateFluentPattern,
    definition: Formula,
    theory: BasicActionTheory,
    situation: SituationVar = _SIT,
) -> Tuple[EffectAxiom, ...]:
    """``EffOn(A(x), F(y), D_l)``: the effect axioms of action ``action`` on the
    new fluent ``fluent`` whose definition is the situation-suppressed LL formula
    ``definition`` (= ``m(F(y))``).

    The positive condition is ``~m(F(y))[s] & R[m(F(y)), A(x)]`` and the negative
    one is ``m(F(y))[s] & R[~m(F(y)), A(x)]``; a condition that simplifies to
    ``False`` is dropped (``A`` cannot make ``F`` change that way)."""
    program = PrimAction(action.name, action.params)
    defn_at_s = restore_situation(definition, situation)
    effects = []

    positive = simplify(And((
        Not(defn_at_s),
        regress_through_program(definition, program, situation, theory),
    )))
    if not isinstance(positive, Bottom):
        effects.append(EffectAxiom(True, action, fluent, situation, positive))

    negative = simplify(And((
        defn_at_s,
        regress_through_program(Not(definition), program, situation, theory),
    )))
    if not isinstance(negative, Bottom):
        effects.append(EffectAxiom(False, action, fluent, situation, negative))

    return tuple(effects)


# ---------------------------------------------------------------------------
# Assembling the abstract theory
# ---------------------------------------------------------------------------

def add_hl_fluents(
    theory: BasicActionTheory,
    mapping: RefinementMapping,
    new_fluents: Iterable[str],
    name: str | None = None,
    simplify_conditions: bool = False,
    situation: SituationVar = _SIT,
    action_var: ActionVar = _ACT,
) -> BasicActionTheory:
    """Build the HL theory ``AddHLfluents(F+, F^l, D_l, m)`` (Thm 5).

    ``new_fluents`` (= ``F+``) must each be mapped to an LL state formula in
    ``mapping``; the action signature is unchanged.

    With ``simplify_conditions=True`` every emitted condition is run through
    :meth:`Verifier.simplify_modulo` (under ``Phi_sc & Phi_m``), collapsing the
    verbose-but-correct conditions to the clean forms the paper writes by hand.
    Off by default so the synthesized axioms stay byte-for-byte as derived.
    """
    new_fluents = list(new_fluents)

    result = BasicActionTheory(name or f"{theory.name}^h")

    # Fluents: all LL fluents (predicate + functional), plus the new HL fluents.
    for fsym in theory.fluents.values():
        result.register_fluent(fsym)
    for ffsym in theory.functional_fluents.values():
        result.register_functional_fluent(ffsym)
    for fname in new_fluents:
        params = mapping.fluents[fname].params
        result.register_fluent(PredicateFluentSymbol(fname, tuple(p.sort for p in params)))

    # Actions are unchanged.
    for asym in theory.actions.values():
        result.register_action(asym)

    # Initial theory: keep D^l_{S0}, add F(x, S0) == m(F(x))[S0] for each new F.
    for ax in theory.initial_axioms:
        result.add_initial_axiom(ax)
    for fname in new_fluents:
        entry = mapping.fluents[fname]
        lhs = PredicateFluent(fname, entry.params, S0())
        axiom: Formula = Iff(lhs, restore_situation(entry.formula, S0()))
        if entry.params:
            axiom = Forall(entry.params, axiom)
        result.add_initial_axiom(axiom)

    # State constraints and precondition axioms are unchanged.
    for sc in theory.state_constraints:
        result.add_state_constraint(sc)
    for pre in theory.precondition_axioms.values():
        result.add_precondition_axiom(pre)

    # Effect axioms: keep the LL ones; add EffOn(A, F) for every action x new F.
    effect_axioms = [
        _normalize_effect_situation(eff, situation) for eff in theory.effect_axioms
    ]
    for fname in new_fluents:
        entry = mapping.fluents[fname]
        fpattern = PredicateFluentPattern(fname, entry.params)
        for aname in theory.actions:
            action = _action_pattern(theory, aname)
            effect_axioms.extend(
                synthesize_fluent_effects(action, fpattern, entry.formula, theory, situation)
            )
    for eff in effect_axioms:
        result.add_effect_axiom(eff)

    # Functional effect axioms are carried over unchanged (new HL fluents are
    # predicate fluents and do not affect the LL functional fluents).
    functional_effects = [
        _normalize_functional_effect_situation(eff, situation)
        for eff in theory.functional_effect_axioms
    ]
    for eff in functional_effects:
        result.add_functional_effect_axiom(eff)

    # Successor state axioms via the usual (Reiter) method over the extended set.
    fluent_patterns = tuple(_fluent_pattern(f) for f in result.fluents.values())
    for ssa in gen_reiter_ssas(fluent_patterns, tuple(effect_axioms), action_var, situation):
        result.add_successor_state_axiom(
            SuccessorStateAxiom(ssa.fluent, ssa.action, ssa.situation, simplify(ssa.rhs))
        )

    ff_patterns = tuple(_functional_fluent_pattern(f) for f in result.functional_fluents.values())
    for ssa in gen_functional_reiter_ssas(ff_patterns, tuple(functional_effects), action_var, situation):
        result.add_functional_successor_state_axiom(
            FunctionalSuccessorStateAxiom(ssa.fluent, ssa.action, ssa.situation, simplify(ssa.rhs))
        )

    if simplify_conditions:
        from sitkit.smt.verifier import Verifier
        from absynth.simplify_pass import simplify_conditions_in_place
        simplify_conditions_in_place(result, Verifier(result, mapping), situation)

    return result
