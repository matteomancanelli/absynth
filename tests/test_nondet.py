"""Parameter-independence check (paper: PIndep and Thm 9; Thm 7 SameHLState)."""

import pytest
import z3

from sitkit.sitcalc.terms import (
    Sort, Var, NUMBER, IntLiteral, Plus, SituationVar, ActionVar, ActionConst,
    FunctionalFluentTerm,
)
from sitkit.sitcalc.formulas import (
    PredicateFluent, SuppressedPredicateFluent, And, Or, Not, Eq, Iff, Forall, Exists,
)
from sitkit.sitcalc.axioms import (
    EffectAxiom, ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom,
    FunctionalEffectAxiom, FunctionalFluentPattern,
)
from sitkit.sitcalc.situation_ops import suppress_situation
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.symbols import (
    ActionSymbol, PredicateFluentSymbol, FunctionalFluentSymbol,
)
from sitkit.smt.verifier import Verifier
from absynth.nondet import (
    params_independent, param_dependence_countermodel,
    ParamDependence, ParamDependenceError, suppress_params,
)

OBJ = Sort("Object")
x = Var("x", OBJ)
z = Var("z", NUMBER)
p = Var("p", NUMBER)
s = SituationVar("s")


def F(sit): return PredicateFluent("F", (x,), sit)
def G(sit): return PredicateFluent("G", (x,), sit)
def H(sit): return PredicateFluent("H", (x,), sit)
def f(sit): return FunctionalFluentTerm("f", (x,), sit, NUMBER)


def _base_theory(name="t", functional=False):
    th = BasicActionTheory(name)
    th.register_action(ActionSymbol("ad", (OBJ, NUMBER)))
    for n in ("F", "G", "H"):
        th.register_fluent(PredicateFluentSymbol(n, (OBJ,)))
    if functional:
        th.register_functional_fluent(FunctionalFluentSymbol("f", (OBJ,), NUMBER))
    return th


# z-dependent condition: (z = 0 & G) | (~(z = 0) & H).
_Z_DEPENDENT = Or((
    And((Eq(z, IntLiteral(0)), G(s))),
    And((Not(Eq(z, IntLiteral(0))), H(s))),
))


# -- predicate effect axioms -----------------------------------------------

def test_dependent_predicate_effect_is_detected():
    th = _base_theory()
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, _Z_DEPENDENT))
    assert not params_independent(th, "ad", (z,))
    dep = param_dependence_countermodel(th, "ad", (z,))
    assert isinstance(dep, ParamDependence)
    assert dep.fluent == "F" and dep.polarity == "+"
    assert isinstance(dep.model, z3.ModelRef)


def test_negative_polarity_reported():
    th = _base_theory()
    th.add_effect_axiom(EffectAxiom(
        False, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, _Z_DEPENDENT))
    dep = param_dependence_countermodel(th, "ad", (z,))
    assert dep.fluent == "F" and dep.polarity == "-"


def test_condition_without_resolution_params_is_independent():
    th = _base_theory()
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, G(s)))
    assert params_independent(th, "ad", (z,))
    assert param_dependence_countermodel(th, "ad", (z,)) is None


def test_state_constraint_can_make_it_independent():
    # Under Phi_sc: G == H, the z-dependent condition collapses to G -- independent.
    th = _base_theory()
    th.add_state_constraint(Forall((x,), Iff(G(s), H(s))))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, _Z_DEPENDENT))
    assert params_independent(th, "ad", (z,))


def test_only_the_named_action_is_checked():
    # A z-dependent effect on a *different* action must not trip the check.
    th = _base_theory()
    th.register_action(ActionSymbol("other", (OBJ, NUMBER)))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("other", (x, z)), PredicateFluentPattern("F", (x,)), s, _Z_DEPENDENT))
    assert params_independent(th, "ad", (z,))


def test_empty_resolution_params_is_trivially_independent():
    th = _base_theory()
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, _Z_DEPENDENT))
    assert params_independent(th, "ad", ())


# -- functional effect axioms ----------------------------------------------

def test_dependent_functional_effect_is_detected():
    # The effect fires only when z = 0, so different z give different new values.
    th = _base_theory(functional=True)
    cond = And((Eq(z, IntLiteral(0)), Eq(f(s), p)))
    th.add_functional_effect_axiom(FunctionalEffectAxiom(
        ActionPattern("ad", (x, z)), FunctionalFluentPattern("f", (x,), p, NUMBER),
        s, cond, Plus(p, IntLiteral(100))))
    assert not params_independent(th, "ad", (z,))
    dep = param_dependence_countermodel(th, "ad", (z,))
    assert dep.fluent == "f" and dep.polarity == "="


def test_independent_functional_effect():
    th = _base_theory(functional=True)
    th.add_functional_effect_axiom(FunctionalEffectAxiom(
        ActionPattern("ad", (x, z)), FunctionalFluentPattern("f", (x,), p, NUMBER),
        s, Eq(f(s), p), Plus(p, IntLiteral(100))))
    assert params_independent(th, "ad", (z,))


# -- error type ------------------------------------------------------------

def test_param_dependence_error_carries_the_witness():
    dep = ParamDependence("F", "+", None)
    err = ParamDependenceError(dep)
    assert err.dependence is dep
    assert "F" in str(err)


# -- SuppressParams --------------------------------------------------------

a_act = ActionVar("a")


def _suppressable_theory():
    """A^d(x, z) with a z-independent precondition and a z-independent positive
    effect on F -- so the parameters can be suppressed."""
    th = _base_theory()
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("ad", (x, z)), s, G(s)))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, _independent()))
    return th


def _independent():
    # (z = 0 & G) | (~(z = 0) & G)  --  logically just G, but z-shaped.
    return Or((
        And((Eq(z, IntLiteral(0)), G(s))),
        And((Not(Eq(z, IntLiteral(0))), G(s))),
    ))


def test_suppress_drops_the_action_and_introduces_the_hl_one():
    th = _suppressable_theory()
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    assert "ad" not in result.actions
    assert "a" in result.actions
    assert result.actions["a"].arg_sorts == (OBJ,)
    result.assert_valid()


def test_suppress_existentially_closes_the_effect_condition():
    th = _suppressable_theory()
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    (eff,) = [e for e in result.effect_axioms if e.action.name == "a"]
    # The condition is exists z. (original), and z is no longer free.
    assert isinstance(eff.condition, Exists)
    assert z in eff.condition.vars
    assert z not in _fv(eff.condition)


def test_suppress_drops_a_vacuous_quantifier_in_the_precondition():
    # The precondition G(x, s) does not mention z, so no exists z is introduced.
    th = _suppressable_theory()
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    pre = result.precondition_axioms["a"]
    assert pre.rhs == G(s)


def test_suppress_is_semantically_correct_via_smt():
    # The suppressed effect condition exists z. ((z=0&G)|(~z=0&G)) == G.
    th = _suppressable_theory()
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    (eff,) = [e for e in result.effect_axioms if e.action.name == "a"]
    v = Verifier(result)
    assert v.equivalent(suppress_situation(eff.condition), SuppressedPredicateFluent("G", (x,)))


def test_suppress_gate_raises_on_dependence():
    th = _base_theory()
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("ad", (x, z)), s, G(s)))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (x,)), s, _Z_DEPENDENT))
    with pytest.raises(ParamDependenceError) as excinfo:
        suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    assert excinfo.value.dependence.fluent == "F"


def test_suppress_keeps_other_actions():
    th = _suppressable_theory()
    th.register_action(ActionSymbol("keep", (OBJ,)))
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("keep", (x,)), s, G(s)))
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    assert "keep" in result.actions
    assert "keep" in result.precondition_axioms


def test_suppress_functional_effect():
    # DPabs-form functional effect (value == result variable v): the condition
    # relates v to the old value, and suppression closes it over the (absent) z.
    th = BasicActionTheory("fn")
    th.register_action(ActionSymbol("ad", (OBJ, NUMBER)))
    th.register_fluent(PredicateFluentSymbol("G", (OBJ,)))
    th.register_functional_fluent(FunctionalFluentSymbol("f", (OBJ,), NUMBER))
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("ad", (x, z)), s, G(s)))
    v = Var("v", NUMBER)

    def f(sit): return FunctionalFluentTerm("f", (x,), sit, NUMBER)
    cond = And((Not(Eq(f(s), v)), Eq(v, Plus(f(s), IntLiteral(100)))))
    th.add_functional_effect_axiom(FunctionalEffectAxiom(
        ActionPattern("ad", (x, z)), FunctionalFluentPattern("f", (x,), v, NUMBER), s, cond, value=v))
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    result.assert_valid()
    (feff,) = [e for e in result.functional_effect_axioms if e.action.name == "a"]
    assert feff.value == v
    assert "f" in result.functional_ssas


def test_suppress_ssa_is_capture_safe_with_two_effect_axioms():
    # Two positive effects on F named over different fluent parameters (u vs w),
    # each with a z-shaped-but-independent condition. Suppression introduces a
    # nested exists z into both, and the SSA synthesis renames w -> u through the
    # nested quantifier. The result must be SMT-equivalent to the clean form:
    #   F(u, do(a, s)) <-> ((exists x. a = a(x)) & (G(u) | H(u))) | F(u).
    u, w = Var("u", OBJ), Var("w", OBJ)
    th = _base_theory("capture")
    th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern("ad", (x, z)), s, G(s)))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (u,)), s,
        Or((And((Eq(z, IntLiteral(0)), PredicateFluent("G", (u,), s))),
            And((Not(Eq(z, IntLiteral(0))), PredicateFluent("G", (u,), s)))))))
    th.add_effect_axiom(EffectAxiom(
        True, ActionPattern("ad", (x, z)), PredicateFluentPattern("F", (w,)), s,
        Or((And((Eq(z, IntLiteral(0)), PredicateFluent("H", (w,), s))),
            And((Not(Eq(z, IntLiteral(0))), PredicateFluent("H", (w,), s)))))))
    result = suppress_params(th, ActionPattern("a", (x,)), "ad", (z,))
    result.assert_valid()

    ssa = result.successor_state_axioms["F"]
    param = ssa.fluent.params[0]  # the canonical fluent parameter (u)
    exists_a = Exists((x,), Eq(a_act, ActionConst("a", (x,))))
    expected = Or((
        And((exists_a, Or((SuppressedPredicateFluent("G", (param,)),
                           SuppressedPredicateFluent("H", (param,)))))),
        SuppressedPredicateFluent("F", (param,)),
    ))
    v = Verifier(result)
    assert v.equivalent(suppress_situation(ssa.rhs), expected)


def _fv(formula):
    from sitkit.sitcalc.substitution import free_object_vars
    return free_object_vars(formula)


# -- example smoke test ----------------------------------------------------

def test_examples_nondet_runs(capsys):
    """examples/nondet.py runs end-to-end (the paper's failing case + a clean pass)."""
    import importlib.util
    import pathlib
    path = pathlib.Path(__file__).resolve().parents[1] / "examples" / "nondet.py"
    spec = importlib.util.spec_from_file_location("ex_nondet", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.travel_example()
    mod.clean_pass_example()
    out = capsys.readouterr().out
    assert "parameter independence (PIndep): NO" in out
    assert "parameter independence (PIndep): yes" in out
    assert "SuppressParams" in out
