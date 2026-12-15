"""DropLLfluents: state abstraction by dropping LL fluents (paper, Thm 6).

The dual of :mod:`add_hl_fluents`. Having introduced HL fluents that *summarize*
some low-level detail (e.g. ``BookedHotelRoom(c,r,h) = SelectedHotelRoom(c,r,h) &
PaidHotelRoom(c,r,h)``), the engineer now wants to *drop* the summarized LL fluents
``F-`` so the abstract state no longer tracks them. After this step the HL fluent
set is ``F^h = F^l \\ F-`` (the action signature is unchanged, ``A^h = A^l``).

Dropping is only sound when the LL fluents we remove carry no information that the
surviving HL fluents fail to capture *across action effects*. The module does two
things:

  * **The conditions of Thm 6 (what makes the step sound).** The constructed
    ``D^h`` is a sound abstraction if its precondition and effect conditions are
    equivalent to the LL ones modulo ``Phi_m & Phi_sc & D_coa`` and contain *no
    occurrences of the dropped fluents*, its SSAs are derived from its effect
    axioms, and its initial axioms are entailed (under ``m``) by the LL ones and
    do not mention dropped fluents. Thm 6 does not assume that ``m`` is Markovian.
    We build such a ``D^h`` by **elimination**: replace every subformula equal to
    ``m(F(x))`` by the HL fluent ``F(x)`` (the technique the paper describes for
    preconditions and effect antecedents), drop effect axioms whose affected
    fluent is dropped, drop initial axioms that mention a dropped fluent, and
    re-derive the SSAs by the usual (Reiter) method. Every rewritten condition is
    checked to be equivalent to the original with the SMT solver, under
    ``Phi_sc & Phi_m`` with the object constants pairwise distinct (the unique-name
    part of ``D_coa``; domain closure is not assumed, so the check is, if anything,
    stricter than the theorem). If after elimination an axiom *still* mentions a
    dropped fluent, the step fails with a diagnostic naming the offending axiom --
    the situation the paper warns about, where the dropped fluent does not appear
    inside an ``m(F)`` image. Condition 1 (``D^l_{S0} |= m(D^h_{S0})``) is not
    checked by the solver: the kept initial axioms are LL axioms, so it holds
    whenever ``D^l_{S0}`` contains ``F(x, S0) == m(F(x))[S0]`` for each mapped HL
    fluent they mention, as it does after an AddHLfluents step with the same
    mapping.

  * **A one-step Markovianity check (a diagnostic).** Markovianity of ``m`` is a
    *definition* (paper, section "State/Predicate Abstraction", slightly adapted
    from Luo et al. 2020): HL action sequences that reach the same HL state must
    agree on the executability and on the HL effects of every HL action. It is
    necessary for a sound or complete abstraction to exist, but it is not a premise
    of Thm 6. Before eliminating, we run a one-step test with the SMT solver over
    *two situation snapshots* (paper, section "Implementation"): a primed and an
    unprimed copy of the LL fluents, both satisfying ``Phi_sc & Phi_m``, that agree
    on every surviving HL fluent (``SameHLState``); we check that every action's
    precondition and every HL fluent's regressed successor value coincide across
    the two. A failure returns a countermodel -- two LL states the proposed
    abstraction cannot tell apart but that the LL theory distinguishes after some
    action (this is what breaks on the paper's ``redeemRewardPoints`` example).

    The test is **conservative**. It ranges over all states that satisfy the
    background, not only reachable ones, so with weak state constraints
    ``Phi_sc`` it can reject a step that would be sound. It is used as a filter
    (``check_markovian=True``, the default) because it yields a countermodel,
    which the elimination step alone cannot give.

Completeness (Thm 6, last clause) additionally needs ``m(D^h_{S0}) |= D^l_{S0}``;
:func:`is_complete_drop` checks it.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Set, Tuple

from sitkit.sitcalc.terms import (
    Var, SituationVar, ActionVar, ActionConst, DoTerm, S0,
    Term, FunctionalFluentTerm, SuppressedFunctionalFluent,
)
from sitkit.sitcalc.formulas import (
    Formula, Top, Bottom, And, Or, Iff, Eq, Forall,
    Predicate, PredicateFluent, SuppressedPredicateFluent,
)
from sitkit.sitcalc.axioms import (
    PredicateFluentPattern, ActionPreconditionAxiom,
    SuccessorStateAxiom, EffectAxiom,
    FunctionalFluentPattern, FunctionalSuccessorStateAxiom, FunctionalEffectAxiom,
)
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.symbols import PredicateFluentSymbol, FunctionalFluentSymbol
from sitkit.sitcalc.simplification import simplify
from sitkit.sitcalc.substitution import subst_formula
from sitkit.sitcalc.situation_ops import suppress_situation, restore_situation
from sitkit.sitcalc.ssa import gen_reiter_ssas, gen_functional_reiter_ssas
from sitkit.sitcalc.regression import regress
from sitkit.sitcalc.traversal import (
    immediate_terms, immediate_subterms, immediate_subformulas,
    map_immediate_subformulas, map_immediate_subterms, map_immediate_terms,
)
from sitkit.abstraction.mapping import RefinementMapping

# Canonical action/situation variables for the synthesized axioms.
_SIT = SituationVar("s")
_ACT = ActionVar("a")

# Marker appended to a fluent's name to build its "primed" (second-snapshot) copy.
_PRIME = "$prime"


class DropFluentError(Exception):
    """Raised when dropping LL fluents cannot yield a sound abstraction.

    ``countermodel`` (when present) is a Z3 model witnessing a failure of the
    one-step Markovianity check: two LL states that satisfy the background and
    agree on all HL fluents but diverge after some action. ``residual`` (when present) names a dropped fluent that could not be
    eliminated from an axiom, together with that axiom's pretty-printed form.
    """

    def __init__(self, message: str, *, countermodel=None, residual: Optional[str] = None):
        super().__init__(message)
        self.countermodel = countermodel
        self.residual = residual


# ---------------------------------------------------------------------------
# Fluent-occurrence inspection
# ---------------------------------------------------------------------------

def _functional_fluent_names_term(term: Term) -> Set[str]:
    out: Set[str] = set()
    if isinstance(term, (FunctionalFluentTerm, SuppressedFunctionalFluent)):
        out.add(term.name)
    for sub in immediate_subterms(term):
        out |= _functional_fluent_names_term(sub)
    return out


def fluent_names(formula: Formula) -> Set[str]:
    """All (suppressed or explicit) predicate *and* functional fluent names
    occurring in ``formula`` (functional fluents live inside the atoms' terms)."""
    out: Set[str] = set()
    if isinstance(formula, (PredicateFluent, SuppressedPredicateFluent)):
        out.add(formula.name)
    for t in immediate_terms(formula):
        out |= _functional_fluent_names_term(t)
    for sub in immediate_subformulas(formula):
        out |= fluent_names(sub)
    return out


def mentions_any(formula: Formula, names: Set[str]) -> bool:
    return bool(fluent_names(formula) & names)


# ---------------------------------------------------------------------------
# Priming: a second, independent snapshot of the LL fluents
# ---------------------------------------------------------------------------

def prime_term(term: Term) -> Term:
    """Rename every functional fluent in ``term`` to its primed copy."""
    if isinstance(term, SuppressedFunctionalFluent):
        return SuppressedFunctionalFluent(
            term.name + _PRIME, tuple(prime_term(a) for a in term.args), term.result_sort
        )
    if isinstance(term, FunctionalFluentTerm):
        return FunctionalFluentTerm(
            term.name + _PRIME, tuple(prime_term(a) for a in term.args),
            term.situation, term.result_sort,
        )
    return map_immediate_subterms(term, prime_term)


def prime_formula(formula: Formula) -> Formula:
    """Rename every *fluent* (predicate or functional) in a situation-suppressed
    formula to its primed copy.

    Rigid predicates (``Predicate``) are situation-independent and left alone, so
    the two snapshots share them; only fluents get a second, independent reading.
    """
    if isinstance(formula, SuppressedPredicateFluent):
        return SuppressedPredicateFluent(formula.name + _PRIME, tuple(prime_term(a) for a in formula.args))
    if isinstance(formula, PredicateFluent):
        return PredicateFluent(formula.name + _PRIME, tuple(prime_term(a) for a in formula.args), formula.situation)
    formula = map_immediate_terms(formula, prime_term)
    return map_immediate_subformulas(formula, prime_formula)


# ---------------------------------------------------------------------------
# Structural matching for elimination
# ---------------------------------------------------------------------------

def _match_term(pat, tgt, params: Set[Var], sigma: Dict[Var, object]):
    """Unify pattern term ``pat`` with ``tgt``; only ``params`` vars are flexible."""
    if isinstance(pat, Var) and pat in params:
        if pat in sigma:
            return sigma if sigma[pat] == tgt else None
        sigma = dict(sigma)
        sigma[pat] = tgt
        return sigma
    if type(pat) is not type(tgt):
        return None
    pat_args = getattr(pat, "args", None)
    if pat_args is not None:
        tgt_args = tgt.args
        if getattr(pat, "name", None) != getattr(tgt, "name", None):
            return None
        if len(pat_args) != len(tgt_args):
            return None
        for pa, ta in zip(pat_args, tgt_args):
            sigma = _match_term(pa, ta, params, sigma)
            if sigma is None:
                return None
        return sigma
    if isinstance(pat, DoTerm):
        sigma = _match_term(pat.action, tgt.action, params, sigma)
        if sigma is None:
            return None
        return _match_term(pat.situation, tgt.situation, params, sigma)
    return sigma if pat == tgt else None


def _match_formula(pat: Formula, tgt: Formula, params: Set[Var], sigma):
    """Unify pattern formula ``pat`` with ``tgt``; only ``params`` vars are flexible."""
    if type(pat) is not type(tgt):
        return None

    if isinstance(pat, (Predicate, SuppressedPredicateFluent)):
        if pat.name != tgt.name or len(pat.args) != len(tgt.args):
            return None
        for pa, ta in zip(pat.args, tgt.args):
            sigma = _match_term(pa, ta, params, sigma)
            if sigma is None:
                return None
        return sigma

    pat_terms = immediate_terms(pat)
    tgt_terms = immediate_terms(tgt)
    if len(pat_terms) != len(tgt_terms):
        return None
    for pa, ta in zip(pat_terms, tgt_terms):
        sigma = _match_term(pa, ta, params, sigma)
        if sigma is None:
            return None

    pat_subs = immediate_subformulas(pat)
    tgt_subs = immediate_subformulas(tgt)
    if len(pat_subs) != len(tgt_subs):
        return None
    for ps, ts in zip(pat_subs, tgt_subs):
        sigma = _match_formula(ps, ts, params, sigma)
        if sigma is None:
            return None
    return sigma


# ---------------------------------------------------------------------------
# Elimination: replace m(F(x)) subformulas by the HL fluent F(x)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _Candidate:
    name: str
    params: Tuple[Var, ...]
    definition: Formula  # situation-suppressed


def _candidates(mapping: RefinementMapping, dropped: Set[str]) -> List[_Candidate]:
    """HL fluents whose definition mentions a dropped LL fluent -- these are the
    rewrites that can remove a dropped fluent from an axiom."""
    out: List[_Candidate] = []
    for name, entry in mapping.fluents.items():
        if mentions_any(entry.formula, dropped):
            out.append(_Candidate(name, entry.params, entry.formula))
    return out


def _try_match_whole(node: Formula, cands: List[_Candidate]) -> Optional[Formula]:
    for cand in cands:
        sigma = _match_formula(cand.definition, node, set(cand.params), {})
        if sigma is not None and all(p in sigma for p in cand.params):
            return SuppressedPredicateFluent(cand.name, tuple(sigma[p] for p in cand.params))
    return None


def _rewrite_conjunction(node: And, cands: List[_Candidate]) -> And:
    """Replace, inside a conjunction, any sub-multiset of conjuncts matching an
    HL fluent's conjunctive definition by that HL fluent atom."""
    parts = list(node.parts)
    for cand in cands:
        if not isinstance(cand.definition, And):
            continue
        used: List[int] = []
        sigma: Dict[Var, object] = {}
        ok = True
        for dpart in cand.definition.parts:
            found = False
            for i, part in enumerate(parts):
                if i in used:
                    continue
                trial = _match_formula(dpart, part, set(cand.params), dict(sigma))
                if trial is not None:
                    sigma = trial
                    used.append(i)
                    found = True
                    break
            if not found:
                ok = False
                break
        if ok and all(p in sigma for p in cand.params):
            atom = SuppressedPredicateFluent(cand.name, tuple(sigma[p] for p in cand.params))
            remaining = [p for i, p in enumerate(parts) if i not in used]
            parts = [atom, *remaining]
    return And(tuple(parts))


# --- Forgetting fallback (Luo et al. 2020): when a dropped predicate fluent
# is not in the clean m(F) shape but the formula only depends on it *through* an
# m(F) image, we can still remove it by forgetting it under the mapping bridge
# F(x) <-> m(F(x)). This is sound; the caller's SMT equivalence check confirms
# the rewrite preserves meaning under Phi_sc & Phi_m. ---

def _conjuncts(formula: Formula) -> List[Formula]:
    return list(formula.parts) if isinstance(formula, And) else [formula]


def _dropped_pred_atoms(formula: Formula, dropped: Set[str]) -> List[Formula]:
    """Distinct suppressed predicate-fluent atoms whose name is dropped."""
    out: List[Formula] = []

    def walk(f: Formula) -> None:
        if isinstance(f, SuppressedPredicateFluent) and f.name in dropped:
            if f not in out:
                out.append(f)
        for sub in immediate_subformulas(f):
            walk(sub)

    walk(formula)
    return out


def _all_param_substs(def_atoms, present, params):
    """All substitutions over ``params`` matching each ``def_atoms`` pattern to a
    distinct atom in ``present``."""
    results = []

    def rec(i, sigma, used):
        if i == len(def_atoms):
            if all(p in sigma for p in params):
                results.append(sigma)
            return
        for j, atom in enumerate(present):
            if j in used:
                continue
            trial = _match_formula(def_atoms[i], atom, set(params), dict(sigma))
            if trial is not None:
                rec(i + 1, trial, used | {j})

    rec(0, {}, frozenset())
    uniq = []
    seen = set()
    for sg in results:
        key = tuple(sorted((p.name, repr(sg[p])) for p in params))
        if key not in seen:
            seen.add(key)
            uniq.append(sg)
    return uniq


def _forget_bridges(present, mapping: RefinementMapping, dropped: Set[str]) -> List[Formula]:
    """Bridge axioms ``F(x) <-> m(F(x))`` instantiated so that the dropped atoms of
    ``m(F(x))`` line up with the dropped atoms present in the formula."""
    bridges: List[Formula] = []
    for name, entry in mapping.fluents.items():
        if not mentions_any(entry.formula, dropped):
            continue
        d_atoms = [
            c for c in _conjuncts(entry.formula)
            if isinstance(c, SuppressedPredicateFluent) and c.name in dropped
        ]
        if not d_atoms:
            continue
        for sigma in _all_param_substs(d_atoms, present, entry.params):
            lhs = SuppressedPredicateFluent(name, tuple(sigma[p] for p in entry.params))
            bridges.append(Iff(lhs, subst_formula(entry.formula, sigma)))
    return bridges


def _subst_atom(formula: Formula, atom: Formula, value: Formula) -> Formula:
    if formula == atom:
        return value
    return map_immediate_subformulas(formula, lambda g: _subst_atom(g, atom, value))


def _forget_atoms(formula: Formula, atoms: List[Formula]) -> Formula:
    """Existentially forget the propositional ``atoms``: ``exists A. phi`` is
    ``phi[A:=T] | phi[A:=F]`` (repeated)."""
    if not atoms:
        return formula
    first, rest = atoms[0], atoms[1:]
    return Or((
        _forget_atoms(_subst_atom(formula, first, Top()), rest),
        _forget_atoms(_subst_atom(formula, first, Bottom()), rest),
    ))


def _forget_predicate_dropped(
    formula: Formula, mapping: RefinementMapping, dropped: Set[str]
) -> Formula:
    """Forget the dropped *predicate* fluents from ``formula`` under the mapping
    bridges (functional dropped fluents are left untouched -- they range over an
    infinite domain and cannot be Boolean-forgotten)."""
    present = _dropped_pred_atoms(formula, dropped)
    if not present:
        return formula
    bridges = _forget_bridges(present, mapping, dropped)
    if not bridges:
        return formula
    # Only forget atoms a bridge actually ties to a surviving HL fluent; a dropped
    # atom not covered by any bridge (e.g. a lone Paid when Booked = Selected & Paid)
    # is genuinely inexpressible and must remain a residual.
    covered = set()
    for bridge in bridges:
        covered.update(_dropped_pred_atoms(bridge.right, dropped))
    to_forget = [a for a in present if a in covered]
    if not to_forget:
        return formula
    combined = And((formula, *bridges))
    return simplify(_forget_atoms(combined, to_forget))


# --- Integer forgetting (Tier 2): when a dropped *functional* fluent ranges over
# an infinite domain (e.g. rewardPointsBalance over the integers), Boolean
# forgetting cannot remove it. Instead we forget each ground instance f(args) via
# quantifier elimination over linear integer arithmetic: encode the formula
# together with the relevant background instantiated at args, replace f(args) with
# a fresh integer constant, existentially quantify it, run Z3's `qe`, and decode
# the rb-free result back to the AST. An rb-free equivalent need not exist; if `qe`
# fails to eliminate the fluent, it survives as a residual and the step is rejected.
# Whatever `qe` returns is still checked for equivalence by the caller. ---

def _dropped_func_terms(formula: Formula, func_dropped: Set[str]) -> List[Term]:
    """Distinct dropped functional-fluent terms occurring anywhere in ``formula``."""
    out: List[Term] = []

    def walk_term(t: Term) -> None:
        if isinstance(t, (FunctionalFluentTerm, SuppressedFunctionalFluent)) \
                and t.name in func_dropped:
            if t not in out:
                out.append(t)
        for sub in immediate_subterms(t):
            walk_term(sub)

    def walk(f: Formula) -> None:
        for t in immediate_terms(f):
            walk_term(t)
        for sub in immediate_subformulas(f):
            walk(sub)

    walk(formula)
    return out


def _instantiate_background(ax: Formula, arg_tuples, func_dropped: Set[str]) -> List[Formula]:
    """Instantiate a background axiom at the argument tuples of the dropped terms.

    A universally-quantified background fact ``forall p. body`` that mentions a
    dropped functional fluent is instantiated at each matching-arity tuple; an
    unquantified fact that mentions one is kept as-is. Facts not mentioning a
    dropped functional fluent are irrelevant to forgetting it and dropped."""
    if isinstance(ax, Forall):
        if not (fluent_names(ax.body) & func_dropped):
            return []
        out: List[Formula] = []
        for args in arg_tuples:
            if len(args) == len(ax.vars):
                out.append(subst_formula(ax.body, dict(zip(ax.vars, args))))
        return out
    return [ax] if (fluent_names(ax) & func_dropped) else []


def _forget_functional_dropped(
    formula: Formula, theory: BasicActionTheory,
    mapping: RefinementMapping, dropped: Set[str],
) -> Formula:
    """Forget dropped *functional* fluents from ``formula`` via integer QE."""
    import z3
    from sitkit.smt.verifier import Verifier
    from sitkit.smt.decoder import Z3Decoder, DecodingError

    func_dropped = {n for n in dropped if n in theory.functional_fluents}
    if not func_dropped:
        return formula
    terms = _dropped_func_terms(formula, func_dropped)
    if not terms:
        return formula

    v = Verifier(theory, mapping)
    enc = v.encoder
    arg_tuples = {tuple(t.args) for t in terms}

    instantiated: List[Formula] = []
    for ax in v.background:
        instantiated.extend(_instantiate_background(ax, arg_tuples, func_dropped))

    conj = And((formula, *instantiated))
    try:
        z = enc.encode(conj)
        fresh = []
        for t in terms:
            k = z3.FreshConst(z3.IntSort(), "k")
            z = z3.substitute(z, (enc.encode_term(t, {}), k))
            fresh.append(k)
        result = z3.Tactic("qe")(z3.Exists(fresh, z)).as_expr()
        back = simplify(Z3Decoder(enc).decode(z3.simplify(result)))
    except (DecodingError, z3.Z3Exception):
        # QE left a shape we cannot read back (e.g. non-linear): degrade to "not
        # eliminated", so the caller reports the dropped fluent as a residual.
        return formula
    # Only accept the rewrite if QE actually removed the dropped functional fluent.
    return back if not (fluent_names(back) & func_dropped) else formula


def eliminate_dropped_fluents(
    formula: Formula, mapping: RefinementMapping, dropped: Set[str],
    theory: Optional[BasicActionTheory] = None,
) -> Formula:
    """Rewrite a situation-suppressed ``formula`` so it no longer mentions dropped
    fluents, by replacing every ``m(F(x))`` subformula with ``F(x)``.

    This implements the paper's elimination technique (Thm 6). It is a *best effort*
    syntactic rewrite, with two forgetting fallbacks: Boolean forgetting (Luo et al.)
    for dropped *predicate* fluents outside a clean ``m(F)`` shape, and -- when
    ``theory`` is supplied -- integer quantifier-elimination for dropped *functional*
    fluents over an infinite domain. Success is then gated by checking that no
    dropped fluent remains (callers raise :class:`DropFluentError` otherwise) and by
    an SMT equivalence check under ``Phi_sc & Phi_m``.
    """
    cands = _candidates(mapping, dropped)

    if cands:
        def rewrite(node: Formula) -> Formula:
            whole = _try_match_whole(node, cands)
            if whole is not None:
                return whole
            if isinstance(node, And):
                node = _rewrite_conjunction(node, cands)
            return map_immediate_subformulas(node, rewrite)

        result = rewrite(formula)

        # Forgetting fallback for dropped predicate fluents still present.
        if fluent_names(result) & dropped:
            result = _forget_predicate_dropped(result, mapping, dropped)
    else:
        result = formula

    # Integer forgetting for dropped functional fluents (needs the theory).
    if theory is not None and fluent_names(result) & dropped:
        result = _forget_functional_dropped(result, theory, mapping, dropped)

    return result


def _eliminate_uniform(
    formula: Formula, mapping: RefinementMapping, dropped: Set[str],
    situation: SituationVar, theory: Optional[BasicActionTheory] = None,
) -> Formula:
    """Apply elimination to a formula uniform in ``situation`` (suppress, rewrite,
    restore)."""
    rewritten = eliminate_dropped_fluents(
        suppress_situation(formula), mapping, dropped, theory)
    return restore_situation(rewritten, situation)


# ---------------------------------------------------------------------------
# One-step Markovianity check via two snapshots (a conservative diagnostic)
# ---------------------------------------------------------------------------

def _hl_fluent_params(symbol: PredicateFluentSymbol) -> Tuple[Var, ...]:
    return tuple(Var(f"x{i + 1}", srt) for i, srt in enumerate(symbol.arg_sorts))


def _m_image(name: str, params: Tuple[Var, ...], mapping: RefinementMapping) -> Formula:
    """``m(F(params))`` as a situation-suppressed formula (identity for kept fluents)."""
    entry = mapping.fluents.get(name)
    if entry is None:
        return SuppressedPredicateFluent(name, params)
    sigma = dict(zip(entry.params, params))
    return subst_formula(entry.formula, sigma)


def _same_hl_state(theory: BasicActionTheory, mapping: RefinementMapping,
                   dropped: Set[str]) -> Formula:
    """``SameHLState(s, s')`` over the surviving HL fluents, as a suppressed formula
    relating the unprimed and primed snapshots."""
    parts: List[Formula] = []
    for fsym in theory.fluents.values():
        if fsym.name in dropped:
            continue
        params = _hl_fluent_params(fsym)
        image = _m_image(fsym.name, params, mapping)
        eq = Iff(image, prime_formula(image))
        parts.append(Forall(params, eq) if params else eq)
    # Surviving functional fluents agree on their value (they map to themselves;
    # the mapping does not redefine functional fluents).
    for ffsym in theory.functional_fluents.values():
        if ffsym.name in dropped:
            continue
        params = _hl_fluent_params(ffsym)
        image = SuppressedFunctionalFluent(ffsym.name, params, ffsym.result_sort)
        eq = Eq(image, prime_term(image))
        parts.append(Forall(params, eq) if params else eq)
    return And(tuple(parts))


def _markov_obligation(
    theory: BasicActionTheory, mapping: RefinementMapping, dropped: Set[str],
    situation: SituationVar,
) -> Tuple[List[Formula], Formula]:
    """Build the (extra premises, consequent) for the one-step Markovianity check.

    Premises (beyond the verifier's background ``Phi_sc & Phi_m``): the primed
    background and ``SameHLState``. Consequent: for every action, executability
    agrees across snapshots; for every action x surviving HL fluent, the regressed
    successor value agrees across snapshots.
    """
    same = _same_hl_state(theory, mapping, dropped)

    consequent_parts: List[Formula] = []
    counter = 0
    for aname, asym in theory.actions.items():
        counter += 1
        a_params = tuple(
            Var(f"u{counter}_{i + 1}", srt) for i, srt in enumerate(asym.arg_sorts)
        )
        action_term = ActionConst(aname, a_params)

        # Executability: phi_A[s] == phi_A[s'].
        pre = theory.precondition_axioms.get(aname)
        if pre is not None:
            from sitkit.sitcalc.instantiate import instantiate_precondition_axiom
            phi = suppress_situation(
                instantiate_precondition_axiom(pre, action_term, situation)
            )
            consequent_parts.append(Iff(phi, prime_formula(phi)))

        # Effects: for each surviving HL fluent, regressed F(x, do(A, s)) agrees.
        for fsym in theory.fluents.values():
            if fsym.name in dropped:
                continue
            f_params = _hl_fluent_params(fsym)
            do_atom = PredicateFluent(fsym.name, f_params, DoTerm(action_term, situation))
            gamma = suppress_situation(simplify(regress(do_atom, theory)))
            consequent_parts.append(Iff(gamma, prime_formula(gamma)))

        # Functional effects: the regressed successor value agrees (for a fresh
        # value variable, i.e. for every value).
        for ffsym in theory.functional_fluents.values():
            if ffsym.name in dropped:
                continue
            f_params = _hl_fluent_params(ffsym)
            yv = Var(f"yv{counter}", ffsym.result_sort)
            do_term = FunctionalFluentTerm(
                ffsym.name, f_params, DoTerm(action_term, situation), ffsym.result_sort
            )
            gamma = suppress_situation(simplify(regress(Eq(do_term, yv), theory)))
            consequent_parts.append(Iff(gamma, prime_formula(gamma)))

    premises: List[Formula] = [same]
    return premises, And(tuple(consequent_parts))


def _verifier(theory: BasicActionTheory, mapping: RefinementMapping):
    from sitkit.smt.verifier import Verifier
    v = Verifier(theory, mapping)
    # Add the primed background (state constraints + mapping axioms) so the second
    # snapshot is constrained exactly like the first.
    primed = [prime_formula(f) for f in v.background]
    return v, primed


def is_markovian(
    theory: BasicActionTheory, mapping: RefinementMapping,
    dropped_fluents: Iterable[str], situation: SituationVar = _SIT,
) -> bool:
    """Does ``m`` pass the one-step Markovianity check for the given dropped fluents?

    ``True`` means that any two LL states satisfying ``Phi_sc & Phi_m`` that agree
    on the surviving HL fluents also agree, after any single action, on its
    executability and on every surviving HL fluent. This implies Markovianity
    (paper, Luo et al. 2020) whenever every reachable situation satisfies
    ``Phi_sc & Phi_m``. ``False`` does not prove that ``m`` is not Markovian: the
    two states in the countermodel need not be reachable (see the module
    docstring)."""
    return markovian_countermodel(theory, mapping, dropped_fluents, situation) is None


def markovian_countermodel(
    theory: BasicActionTheory, mapping: RefinementMapping,
    dropped_fluents: Iterable[str], situation: SituationVar = _SIT,
):
    """A Z3 model witnessing a failure of the one-step Markovianity check, or
    ``None`` if the check passes.

    The model assigns the (primed/unprimed) LL fluents two states that satisfy the
    background, agree on all surviving HL fluents, and diverge under some action.
    If both states are reachable, this is the concrete reason the abstraction
    would be unsound; the check does not establish reachability.
    """
    dropped = set(dropped_fluents)
    v, primed = _verifier(theory, mapping)
    premises, consequent = _markov_obligation(theory, mapping, dropped, situation)
    return v.entailment_countermodel([*primed, *premises], consequent)


# ---------------------------------------------------------------------------
# Assembling the abstract theory
# ---------------------------------------------------------------------------

def _fluent_pattern(symbol: PredicateFluentSymbol) -> PredicateFluentPattern:
    params = tuple(Var(f"x{i + 1}", sort) for i, sort in enumerate(symbol.arg_sorts))
    return PredicateFluentPattern(symbol.name, params)


def _functional_fluent_pattern(symbol: FunctionalFluentSymbol) -> FunctionalFluentPattern:
    params = tuple(Var(f"x{i + 1}", sort) for i, sort in enumerate(symbol.arg_sorts))
    return FunctionalFluentPattern(symbol.name, params, Var("y", symbol.result_sort), symbol.result_sort)


def _check_equivalence(
    original: Formula, rewritten: Formula, theory: BasicActionTheory,
    mapping: RefinementMapping, situation: SituationVar,
) -> bool:
    """``Phi_sc & Phi_m & D_coa |= original == rewritten`` (Thm 6, conditions 2-3).

    ``Verifier(theory, mapping)`` asserts ``Phi_sc`` (the theory's state
    constraints) and ``Phi_m`` (the mapping axioms) as background, and its encoder
    makes the object constants pairwise distinct (unique names, from ``D_coa``)."""
    from sitkit.smt.verifier import Verifier
    v = Verifier(theory, mapping)
    return v.equivalent(suppress_situation(original), suppress_situation(rewritten))


def drop_ll_fluents(
    theory: BasicActionTheory,
    mapping: RefinementMapping,
    dropped_fluents: Iterable[str],
    name: str | None = None,
    check_markovian: bool = True,
    verify_elimination: bool = True,
    simplify_conditions: bool = False,
    situation: SituationVar = _SIT,
    action_var: ActionVar = _ACT,
) -> BasicActionTheory:
    """Build the HL theory that drops ``F-`` from ``theory`` (Thm 6).

    ``mapping`` must map each HL fluent that *summarizes* dropped LL fluents to its
    LL definition (e.g. ``BookedHotelRoom -> SelectedHotelRoom & PaidHotelRoom``);
    kept fluents are identity. Raises :class:`DropFluentError` if ``m`` fails the
    one-step Markovianity check (only when ``check_markovian=True``; the check is
    conservative, see the module docstring), if a dropped fluent cannot be
    eliminated from some axiom, or if a rewritten condition is not equivalent to
    the original modulo ``Phi_m & Phi_sc & D_coa`` (Thm 6, conditions 2-3).

    With ``simplify_conditions=True`` every emitted condition is run through
    :meth:`Verifier.simplify_modulo` (under the *pre-drop* ``Phi_sc & Phi_m``, which
    still know the dropped fluents) -- collapsing the verbose, integer-QE conditions
    of a functional drop to the clean forms the paper writes by hand. Off by default
    so the synthesized axioms stay byte-for-byte as derived.
    """
    dropped = set(dropped_fluents)

    missing = dropped - set(theory.fluents) - set(theory.functional_fluents)
    if missing:
        raise DropFluentError(f"Cannot drop unknown fluent(s): {sorted(missing)}")

    if check_markovian:
        cm = markovian_countermodel(theory, mapping, dropped, situation)
        if cm is not None:
            raise DropFluentError(
                "One-step Markovianity check failed: there are two LL states, "
                "consistent with the state constraints and mapping axioms, that "
                "agree on all HL fluents but diverge under some action, so dropping "
                f"{sorted(dropped)} may not be sound (the check does not establish "
                "that the two states are reachable).",
                countermodel=cm,
            )

    result = BasicActionTheory(name or f"{theory.name}^h")

    # Fluents: F^h = F^l \ F- (predicate and functional).
    for fsym in theory.fluents.values():
        if fsym.name not in dropped:
            result.register_fluent(fsym)
    for ffsym in theory.functional_fluents.values():
        if ffsym.name not in dropped:
            result.register_functional_fluent(ffsym)

    # Actions are unchanged.
    for asym in theory.actions.values():
        result.register_action(asym)

    def eliminate(formula: Formula, sit: SituationVar, what: str) -> Formula:
        rewritten = _eliminate_uniform(formula, mapping, dropped, sit, theory)
        residual = fluent_names(rewritten) & dropped
        if residual:
            raise DropFluentError(
                f"Could not eliminate dropped fluent(s) {sorted(residual)} from "
                f"{what}; they do not occur inside an m(F) image, so the "
                "abstraction is not expressible without them.",
                residual=", ".join(sorted(residual)),
            )
        if verify_elimination and rewritten != formula:
            if not _check_equivalence(formula, rewritten, theory, mapping, sit):
                raise DropFluentError(
                    f"Elimination of dropped fluents from {what} is not "
                    "equivalence-preserving under the state constraints and "
                    "mapping axioms."
                )
        return rewritten

    # Initial axioms: keep those not mentioning a dropped fluent (Thm 6, cond. 1).
    for ax in theory.initial_axioms:
        if not mentions_any(ax, dropped):
            result.add_initial_axiom(ax)

    # State constraints: eliminate dropped fluents where possible. A constraint
    # that, after elimination, still mentions a dropped fluent constrained only
    # hidden state, so it is simply not tracked at the HL level (like an initial
    # axiom about a dropped fluent) -- we drop it rather than fail.
    for sc in theory.state_constraints:
        rewritten = _eliminate_uniform(sc, mapping, dropped, situation, theory)
        if fluent_names(rewritten) & dropped:
            continue
        if verify_elimination and rewritten != sc:
            if not _check_equivalence(sc, rewritten, theory, mapping, situation):
                raise DropFluentError(
                    "Elimination of dropped fluents from a state constraint is not "
                    "equivalence-preserving under the state constraints and mapping axioms."
                )
        result.add_state_constraint(rewritten)

    # Precondition axioms: eliminate dropped fluents (Thm 6, cond. 2).
    for pre in theory.precondition_axioms.values():
        rhs = eliminate(pre.rhs, pre.situation, f"the precondition of {pre.action.name}")
        result.add_precondition_axiom(
            ActionPreconditionAxiom(pre.action, pre.situation, simplify(rhs))
        )

    # Effect axioms: drop those affecting a dropped fluent; eliminate the rest
    # (Thm 6, cond. 3).
    effect_axioms: List[EffectAxiom] = []
    for eff in theory.effect_axioms:
        if eff.fluent.name in dropped:
            continue
        cond = eliminate(
            eff.condition, eff.situation,
            f"an effect axiom of {eff.action.name} on {eff.fluent.name}",
        )
        effect_axioms.append(
            EffectAxiom(eff.positive, eff.action, eff.fluent, eff.situation, simplify(cond))
        )
    for eff in effect_axioms:
        result.add_effect_axiom(eff)

    # Functional effect axioms: drop those affecting a dropped functional fluent;
    # eliminate dropped fluents from the rest.
    functional_effects: List[FunctionalEffectAxiom] = []
    for eff in theory.functional_effect_axioms:
        if eff.fluent.name in dropped:
            continue
        cond = eliminate(
            eff.condition, eff.situation,
            f"a functional effect axiom of {eff.action.name} on {eff.fluent.name}",
        )
        functional_effects.append(
            FunctionalEffectAxiom(eff.action, eff.fluent, eff.situation, simplify(cond), eff.value)
        )
    for eff in functional_effects:
        result.add_functional_effect_axiom(eff)

    # Successor state axioms via the usual (Reiter) method (Thm 6, cond. 4).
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

    # Opt-in: collapse the (verbose) emitted conditions to clean forms, modulo the
    # *pre-drop* background (Phi_sc & Phi_m still know the dropped fluents -- needed
    # to relate a surviving HL fluent to the LL detail it summarizes).
    if simplify_conditions:
        from sitkit.smt.verifier import Verifier
        from absynth.simplify_pass import simplify_conditions_in_place
        simplify_conditions_in_place(result, Verifier(theory, mapping), situation)

    return result


# ---------------------------------------------------------------------------
# Completeness side-condition (Thm 6, final clause)
# ---------------------------------------------------------------------------

def is_complete_drop(
    ll: BasicActionTheory, hl: BasicActionTheory, mapping: RefinementMapping,
) -> bool:
    """``m(D^h_{S0}) |= D^l_{S0}`` -- the extra condition for the drop to also be a
    *complete* abstraction (Thm 6, last clause).

    Checks that the *mapped* HL initial axioms (``m`` already applied) entail each
    LL initial axiom. The mapping axioms ``Phi_m`` are deliberately *not* assumed
    -- the ``m`` is folded into the premises -- though the LL state constraints are.
    """
    from sitkit.smt.verifier import Verifier
    v = Verifier(ll)  # state constraints only, no Phi_m
    premises = [suppress_situation(mapping.map_formula(ax)) for ax in hl.initial_axioms]
    for ax in ll.initial_axioms:
        if not v.entails(premises, suppress_situation(ax)):
            return False
    return True
