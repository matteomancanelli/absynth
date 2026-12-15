"""Demo: abstracting a *nondeterministic* mapped program (paper, section
"Abstraction of Nondeterministic Programs").

Determinize + DPabs (``ndpabs``), the parameter-independence check (PIndep and
Thm 9; Thm 7 SameHLState), and SuppressParams. Two runs:

1. **Travel (the paper's example).** Starting from ``D^{ta03}`` (built by the
   DPabs / AddHLfluents / DropLLfluents chain), the HL action ``bookAccommodation(c,ac)`` is mapped to the
   *nondeterministic* program

       (Hotel(ac)?; pi r. bookHotelRoom(c,r,ac))
     | (AirBnb(ac)?; pi r. bookAirBnbRoom(c,r,ac))

   ``Determinize`` turns it into the deterministic

       if z1 = 0 then Hotel(ac)?; bookHotelRoom(c,y1,ac)
                 else AirBnb(ac)?; bookAirBnbRoom(c,y2,ac) endif

   with resolution parameters ``y1, y2, z1``; DPabs synthesizes ``D^{ta05}`` (its
   precondition and six effect axioms). The parameter-independence check then
   **fails** -- the effects on the room-level fluents genuinely depend on which
   room was picked -- and the tool returns a countermodel. This is the paper's own
   narrative: to suppress the parameters one must *first* perform state abstraction
   until the action is deterministic wrt the HL fluents. (That final
   ``D^{ta06}`` step needs the counting operator ``#r.φ`` -- see the notes at the
   bottom -- so it is not assembled here.)

2. **A clean pass + SuppressParams.** Two indistinguishable low-level openings,
   ``openLatch(x)`` and ``openHandle(x)``, with the same effect (``Open`` becomes
   true). The HL action ``open(x)`` is mapped to ``openLatch(x) | openHandle(x)``.
   Determinize exposes a resolution parameter ``z1``, but because both branches
   have the same HL effect the independence check **passes**, and SuppressParams
   drops ``z1`` to give a clean deterministic ``open(x)``.
"""

from pathlib import Path

from sitkit.io.loader import load_theory, load_mapping
from absynth.dpabs import dpabs
from absynth.add_hl_fluents import add_hl_fluents
from absynth.drop_ll_fluents import drop_ll_fluents
from sitkit.abstraction.mapping import RefinementMapping
from absynth.nondet import (
    params_independent, param_dependence_countermodel, suppress_params,
)
from sitkit.golog.determinize import determinize
from sitkit.sitcalc.axioms import ActionPattern
from sitkit.io.printing import pp_program, pp_precondition_axiom, pp_formula


def _rule(title):
    print("\n" + "=" * 72 + f"\n{title}\n" + "=" * 72)


def _ndpabs(theory, mapping, action, dropped, name, simplify=False):
    """Determinize ``action``'s mapped program, then DPabs. Returns
    ``(theory^d, resolution_params, hl_action_pattern)``."""
    entry = mapping.actions[action]
    det = determinize(entry.program, avoid={p.name for p in entry.params})
    res = det.pick_params + det.branch_params
    print(f"  m({action}({', '.join(p.name for p in entry.params)})) determinized:")
    print(f"    {pp_program(det.program)}")
    print(f"    resolution parameters: {', '.join(p.name for p in res) or '(none)'}")
    dm = RefinementMapping()
    dm.map_action_to(action, entry.params + res, det.program)
    result = dpabs(theory, dm, new_actions=[action], dropped_actions=dropped,
                   name=name, simplify_conditions=simplify)
    return result, res, ActionPattern(action, entry.params)


# ---------------------------------------------------------------------------
# 1. Travel: the paper's example, up to the failing independence check.
# ---------------------------------------------------------------------------

def travel_example():
    _rule("1. Travel (AAAI 2027): bookAccommodation, a nondeterministic program")

    # Build D^{ta03} via the DPabs / AddHLfluents / DropLLfluents chain.
    d01 = load_theory(Path(__file__).resolve().parent / "yaml" / "travel.yaml")
    m1 = load_mapping({"actions": {"bookHotelRoom(c,r,h)":
        "selectHotelRoom(c,r,h); "
        "if HasRewardPlan(c,h) then applyHotelReward(c,r,h) endif; "
        "payHotelRoom(c,r,h)"}}, d01)
    d02 = dpabs(d01, m1, new_actions=["bookHotelRoom"],
                dropped_actions=["selectHotelRoom", "payHotelRoom", "applyHotelReward"],
                name="D_ta02")
    m2 = load_mapping({"fluents": {"BookedHotelRoom(c,r,h)":
        "SelectedHotelRoom(c,r,h) & PaidHotelRoom(c,r,h)"}}, d02)
    d02p = add_hl_fluents(d02, m2, new_fluents=["BookedHotelRoom"], name="D_ta02+")
    d03 = drop_ll_fluents(d02p, m2, ["SelectedHotelRoom", "PaidHotelRoom"], name="D_ta03")
    print(f"  base D^ta03: actions={sorted(d03.actions)}")

    # Map bookAccommodation to a nondeterministic program and ndpabs it.
    m_nd = load_mapping({"actions": {"bookAccommodation(c,ac)":
        "(Hotel(ac)?; pi r. bookHotelRoom(c,r,ac)) "
        "| (AirBnb(ac)?; pi r. bookAirBnbRoom(c,r,ac))"}}, d03)
    d05, res, hl = _ndpabs(d03, m_nd, "bookAccommodation",
                           dropped=["bookHotelRoom", "bookAirBnbRoom"], name="D_ta05")
    assert d05.validate() == []

    print("\n  D^ta05:")
    print("    " + pp_precondition_axiom(d05.precondition_axioms["bookAccommodation"]))
    preds = [e for e in d05.effect_axioms if e.action.name == "bookAccommodation"]
    funcs = [e for e in d05.functional_effect_axioms if e.action.name == "bookAccommodation"]
    print(f"    {len(preds) + len(funcs)} effect axioms:")
    for e in preds:
        print(f"      {'+' if e.positive else '-'} {e.fluent.name}")
    for e in funcs:
        print(f"      = {e.fluent.name}")

    # The independence check: it FAILS -- the effects depend on the resolution
    # parameters, so the parameters cannot yet be suppressed.
    print("\n  parameter independence (PIndep): "
          f"{'yes' if params_independent(d05, 'bookAccommodation', res) else 'NO'}")
    dep = param_dependence_countermodel(d05, "bookAccommodation", res)
    print(f"  -> the effect on {dep.fluent} ({dep.polarity}) depends on {[p.name for p in res]}.")
    print("     Countermodel (two parameter bindings with different effects):")
    print("       " + str(dep.model).replace("\n", "\n       "))
    print("\n  Diagnosis: bookAccommodation is not yet deterministic wrt the HL")
    print("  fluents. The paper's remedy is a further step of STATE abstraction")
    print("  -- summarizing the room-level detail -- after which the check")
    print("  passes and SuppressParams applies. That D^ta06 step needs the")
    print("  counting operator #r.phi (see notes) and is future work.")


# ---------------------------------------------------------------------------
# 2. A clean pass: two indistinguishable openings, then SuppressParams.
# ---------------------------------------------------------------------------

def clean_pass_example():
    _rule("2. Clean pass: open(x) = openLatch(x) | openHandle(x), then SuppressParams")

    theory = load_theory({
        "theory": "D_open", "sorts": ["Object"],
        "constants": [{"name": "door1", "sort": "Object"}],
        "actions": [{"name": "openLatch", "params": ["x"]},
                    {"name": "openHandle", "params": ["x"]}],
        "fluents": [{"name": "Open", "params": ["x"]},
                    {"name": "Broken", "params": ["x"]}],
        "preconditions": {"openLatch": "~Broken(x)", "openHandle": "~Broken(x)"},
        "effects": [{"action": "openLatch", "fluent": "Open(x)"},
                    {"action": "openHandle", "fluent": "Open(x)"}],
        "initial": ["~Open(door1)", "~Broken(door1)"],
    })
    m_nd = load_mapping({"actions": {"open(x)": "openLatch(x) | openHandle(x)"}}, theory)
    d_det, res, hl = _ndpabs(theory, m_nd, "open", dropped=["openLatch", "openHandle"],
                             name="D_open_det", simplify=True)

    ok = params_independent(d_det, "open", res)
    print(f"\n  parameter independence (PIndep): {'yes' if ok else 'NO'}")
    hl_theory = suppress_params(d_det, hl, "open", res, name="D_open_hl",
                                simplify_conditions=True)
    hl_theory.assert_valid()
    print(f"  -> SuppressParams: {sorted(hl_theory.actions)} "
          f"(resolution params {[p.name for p in res]} suppressed)")
    print("    " + pp_precondition_axiom(hl_theory.precondition_axioms["open"]))
    for e in hl_theory.effect_axioms:
        if e.action.name == "open":
            print(f"    effect {'+' if e.positive else '-'} {e.fluent.name}: "
                  f"{pp_formula(e.condition)}")


if __name__ == "__main__":
    travel_example()
    clean_pass_example()
    print("\n" + "-" * 72)
    print("Note: the full travel D^ta06 (the *passing* case after state")
    print("abstraction) needs m(countAvailableRooms(ac)) = #r.(AvailableHotelRoom")
    print("(r,ac) | AvailableAirBnbRoom(r,ac)) -- a cardinality construct the")
    print("fragment does not yet have. It is orthogonal to nondeterminism")
    print("and left as future work.")
