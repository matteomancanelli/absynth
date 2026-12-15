"""Scaling benchmark for the condition-simplification pass.

Measures how the SMT cost of running an abstraction operation with
``simplify_conditions=True`` grows with the size of the theory. Two parts:

  * a *synthetic sweep* over a parametric BAT family (N unary fluents + 2N toggling
    actions; AddHLfluents adds N/2 HL fluents), which isolates the scaling law; and
  * a *travel-chain anchor*, the real running example, per operation.

Findings:
the number of ``Solver.check()`` calls grows *linearly* with the number of
conditions (hence axioms) in the theory -- the pass visits every condition and
each costs a fixed number of calls proportional to its size. Wall-clock time
grows *faster* than linearly, because every call re-encodes and re-checks the
shared background theory, whose size also grows (visible as ~quadratic encode
growth).

Run standalone from the repository root (NOT under pytest -- a fresh process
avoids the shared Z3 global-context contention that inflates timings
mid-suite)::

    python -m bench.scaling

Writes bench/scaling_results.csv and bench/scaling.svg (not tracked by git)."""
import importlib.util
import os

from .smt_counter import Meter
from .svgplot import loglog

from sitkit.sitcalc.terms import Sort, Var, SituationVar, ActionVar, NUMBER
from sitkit.sitcalc.formulas import (
    PredicateFluent, SuppressedPredicateFluent, SuppressedFunctionalFluent,
    And, Top, Comparison, IntLiteral,
)
from sitkit.sitcalc.axioms import (
    ActionPattern, PredicateFluentPattern, ActionPreconditionAxiom, EffectAxiom)
from sitkit.sitcalc.symbols import ActionSymbol, PredicateFluentSymbol
from sitkit.sitcalc.theory import BasicActionTheory
from sitkit.sitcalc.ssa import gen_reiter_ssas
from sitkit.abstraction.mapping import RefinementMapping
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents
from absynth.drop_ll_fluents import drop_ll_fluents

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

OBJ = Sort("Object")
s = SituationVar("s"); a = ActionVar("a"); x = Var("x", OBJ)


def n_conditions(th):
    return (len(th.precondition_axioms) + len(th.state_constraints)
            + len(th.effect_axioms) + len(th.functional_effect_axioms)
            + len(th.successor_state_axioms) + len(th.functional_ssas))


# ----------------------------------------------------------------------------
# Synthetic sweep
# ----------------------------------------------------------------------------

def build_ll(N):
    th = BasicActionTheory(f"L{N}")
    for i in range(N):
        th.register_fluent(PredicateFluentSymbol(f"F{i}", (OBJ,)))
        th.register_action(ActionSymbol(f"set{i}", (OBJ,)))
        th.register_action(ActionSymbol(f"reset{i}", (OBJ,)))
    for i in range(N):
        for act in (f"set{i}", f"reset{i}"):
            th.add_precondition_axiom(ActionPreconditionAxiom(ActionPattern(act, (x,)), s, Top()))
        th.add_effect_axiom(EffectAxiom(
            True, ActionPattern(f"set{i}", (x,)), PredicateFluentPattern(f"F{i}", (x,)), s, Top()))
        th.add_effect_axiom(EffectAxiom(
            False, ActionPattern(f"reset{i}", (x,)), PredicateFluentPattern(f"F{i}", (x,)), s, Top()))
    fps = tuple(PredicateFluentPattern(f.name, (x,)) for f in th.fluents.values())
    for ssa in gen_reiter_ssas(fps, tuple(th.effect_axioms), a, s):
        th.add_successor_state_axiom(ssa)
    return th


def build_mapping(N):
    m = RefinementMapping()
    for j in range(N // 2):
        m.map_fluent_to(f"G{j}", (x,), And((
            SuppressedPredicateFluent(f"F{2*j}", (x,)),
            SuppressedPredicateFluent(f"F{2*j+1}", (x,)))))
    return m


def synthetic_sweep(Ns=(4, 8, 16, 32, 48)):
    rows = []
    print(f"{'N':>4} {'conds':>6} | {'checks':>8} {'encodes':>9} {'qe':>4} {'time':>8} | {'ck/cond':>8}")
    print("-" * 62)
    for N in Ns:
        ll = build_ll(N)
        m = build_mapping(N)
        newf = [f"G{j}" for j in range(N // 2)]
        with Meter() as meter:
            out = add_hl_fluents(ll, m, new_fluents=newf, name=f"H{N}", simplify_conditions=True)
        nc = n_conditions(out)
        rows.append(dict(N=N, conds=nc, checks=meter.checks, encodes=meter.encodes,
                         qe=meter.qe, time=meter.t))
        print(f"{N:>4} {nc:>6} | {meter.checks:>8,} {meter.encodes:>9,} {meter.qe:>4} "
              f"{meter.t:>7.2f}s | {meter.checks/nc:>8.1f}")
    return rows


# ----------------------------------------------------------------------------
# Travel-chain anchor (real running example)
# ----------------------------------------------------------------------------

def _load_example(name):
    """Import ``examples/<name>.py``; the examples are scripts, not a package."""
    path = os.path.join(ROOT, "examples", name + ".py")
    spec = importlib.util.spec_from_file_location("example_" + name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def travel_anchor():
    fx = _load_example("functional")
    c, r, h = fx.c, fx.r, fx.h

    def m2():
        m = RefinementMapping()
        m.map_fluent_to("BookedHotelRoom", (c, r, h), And((
            SuppressedPredicateFluent("SelectedHotelRoom", (c, r, h)),
            SuppressedPredicateFluent("PaidHotelRoom", (c, r, h)))))
        return m

    def m3():
        m = RefinementMapping()
        m.map_fluent_to("HasRewardBenefit", (c, h), And((
            SuppressedPredicateFluent("HasRewardPlan", (c, h)),
            Comparison(">=", SuppressedFunctionalFluent("rewardPointsBalance", (c, h), NUMBER),
                       IntLiteral(100)))))
        return m

    ta01 = fx.ll_theory()
    ta02 = dpabs(ta01, fx.book_mapping(), new_actions=["bookHotelRoom"],
                 dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"], name="D_ta02")
    ta02p = add_hl_fluents(ta02, m2(), new_fluents=["BookedHotelRoom"], name="D_ta02+")
    ta03 = drop_ll_fluents(ta02p, m2(), ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03")
    ta03p = add_hl_fluents(ta03, m3(), new_fluents=["HasRewardBenefit"], name="D_ta03+")

    ops = [
        ("DPabs ta01->ta02", lambda: dpabs(
            ta01, fx.book_mapping(), new_actions=["bookHotelRoom"],
            dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
            name="D_ta02", simplify_conditions=True)),
        ("AddHL +BookedHotelRoom", lambda: add_hl_fluents(
            ta02, m2(), new_fluents=["BookedHotelRoom"], name="D_ta02+", simplify_conditions=True)),
        ("DropLL Selected,Paid", lambda: drop_ll_fluents(
            ta02p, m2(), ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03", simplify_conditions=True)),
        ("AddHL +HasRewardBenefit", lambda: add_hl_fluents(
            ta03, m3(), new_fluents=["HasRewardBenefit"], name="D_ta03+", simplify_conditions=True)),
        ("DropLL rb (integer QE)", lambda: drop_ll_fluents(
            ta03p, m3(), ["AppliedHotelReward", "rewardPointsBalance"], name="D_ta04", simplify_conditions=True)),
    ]
    print(f"\n{'operation':<26} {'conds':>6} | {'checks':>7} {'encodes':>8} {'qe':>4} {'time':>8}")
    print("-" * 64)
    rows = []
    for label, fn in ops:
        with Meter() as meter:
            out = fn()
        nc = n_conditions(out)
        rows.append(dict(op=label, conds=nc, checks=meter.checks, encodes=meter.encodes,
                         qe=meter.qe, time=meter.t))
        print(f"{label:<26} {nc:>6} | {meter.checks:>7,} {meter.encodes:>8,} {meter.qe:>4} {meter.t:>7.2f}s")
    return rows


# ----------------------------------------------------------------------------

def write_csv(path, syn, anc):
    import csv
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["kind", "label", "conditions", "checks", "encodes", "qe", "time_s"])
        for r in syn:
            w.writerow(["synthetic", f"N={r['N']}", r["conds"], r["checks"], r["encodes"], r["qe"], f"{r['time']:.3f}"])
        for r in anc:
            w.writerow(["travel", r["op"], r["conds"], r["checks"], r["encodes"], r["qe"], f"{r['time']:.3f}"])


def write_plot(path, syn):
    """Relative-growth log-log: everything normalized to the smallest theory, so a
    slope of 1 is exactly linear in #conditions."""
    conds = [r["conds"] for r in syn]
    base_c, base_k = conds[0], syn[0]["checks"]
    base_e, base_t = syn[0]["encodes"], syn[0]["time"]
    checks = [r["checks"] / base_k for r in syn]
    encodes = [r["encodes"] / base_e for r in syn]
    times = [r["time"] / base_t for r in syn]
    linref = [cc / base_c for cc in conds]  # slope-1 reference
    loglog(path, [
        ("linear (slope 1)", conds, linref, "#999999", True),
        ("Solver.check calls", conds, checks, "#1f77b4", False),
        ("wall-clock time", conds, times, "#d62728", False),
        ("encode calls", conds, encodes, "#2ca02c", False),
    ], xlabel="theory size  (# conditions)", ylabel="growth  (x smallest theory)",
       title="Simplification-pass cost vs theory size")


def main():
    print("=== synthetic sweep ===")
    syn = synthetic_sweep()
    print("\n  scaling (relative to smallest):")
    print(f"    conditions  x{syn[-1]['conds']/syn[0]['conds']:.1f}   "
          f"checks x{syn[-1]['checks']/syn[0]['checks']:.1f}   "
          f"encodes x{syn[-1]['encodes']/syn[0]['encodes']:.1f}   "
          f"time x{syn[-1]['time']/syn[0]['time']:.1f}")
    print("\n=== travel-chain anchor ===")
    anc = travel_anchor()
    write_csv(os.path.join(HERE, "scaling_results.csv"), syn, anc)
    write_plot(os.path.join(HERE, "scaling.svg"), syn)
    print(f"\nwrote {os.path.join('bench', 'scaling_results.csv')} and bench/scaling.svg")


if __name__ == "__main__":
    main()
