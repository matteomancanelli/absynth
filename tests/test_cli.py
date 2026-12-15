"""The `absynth` command-line driver (show / run)."""

from pathlib import Path

import yaml
import pytest

from absynth.cli import main


YAML_DIR = Path(__file__).resolve().parent.parent / "examples" / "yaml"


def test_show_door(capsys):
    rc = main(["show", str(YAML_DIR / "door.yaml")])
    out = capsys.readouterr().out
    assert rc == 0
    assert "validate: OK" in out
    assert "Poss(unlock(x), s)" in out


def test_run_door_chain(capsys):
    rc = main(["run", str(YAML_DIR / "door_chain.yaml")])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Markovian (one-step check): yes" in out
    assert "[final] door_h3" in out
    # the kept + summary fluents survive, Open is gone
    assert "Accessible" in out and "'Open'" not in out.split("[final]")[1]


def test_run_travel_chain(capsys):
    rc = main(["run", str(YAML_DIR / "travel_chain.yaml")])
    out = capsys.readouterr().out
    assert rc == 0
    assert out.count("validate: OK") >= 4   # base + 3 steps
    assert "[final] D_ta03" in out
    final = out.split("[final]")[1]
    assert "SelectedHotelRoom" not in final and "PaidHotelRoom" not in final
    assert "bookHotelRoom" in final and "rewardPointsBalance" in final


HIDDEN_CHAIN = {
    "theory": {
        "theory": "hidden",
        "sorts": ["Object"],
        "actions": [{"name": "act", "params": ["x"]}],
        # Summary is introduced by the AddHLfluents step below, not pre-declared.
        "fluents": [{"name": n, "params": ["x"]} for n in ("Hidden", "Other", "Flag")],
        "preconditions": {"act": "true"},
        # Flag becomes true exactly when the hidden fluent held: an effect on a
        # kept fluent that depends on detail the summary throws away.
        "effects": [{"action": "act", "fluent": "Flag(x)", "condition": "Hidden(x)"}],
    },
    "steps": [
        {
            "op": "add_hl_fluents",
            "name": "hidden+",
            "mapping": {"fluents": {"Summary(x)": "Hidden(x) | Other(x)"}},
            "new_fluents": ["Summary"],
        },
        {
            "op": "drop_ll_fluents",
            "name": "hidden_h",
            "mapping": {"fluents": {"Summary(x)": "Hidden(x) | Other(x)"}},
            "dropped_fluents": ["Hidden"],
        },
    ],
}


def test_run_non_markovian_drop_surfaces_countermodel(tmp_path, capsys):
    chain = tmp_path / "hidden_chain.yaml"
    chain.write_text(yaml.safe_dump(HIDDEN_CHAIN))
    rc = main(["run", str(chain)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "Markovian (one-step check): NO" in out
    assert "DropFluentError" in out
    assert "countermodel" in out.lower()


def test_run_nondet_chain(capsys):
    rc = main(["run", str(YAML_DIR / "nondet_chain.yaml")])
    out = capsys.readouterr().out
    assert rc == 0
    # ndpabs reports the determinized program and its resolution parameter.
    assert "resolution params: z1" in out
    assert "if z1 = 0 then openLatch(x) else openHandle(x) endif" in out
    # suppress_params passes the independence check and drops z1.
    assert "parameter independence: yes" in out
    final = out.split("[final]")[1]
    assert "open" in final and "openLatch" not in final and "openHandle" not in final


# A nondeterministic action whose two branches have *different* effects: the
# resolution parameter is not independent, so suppress_params must fail with a
# countermodel (the paper's failing nondeterministic case, in miniature).
SPLIT_CHAIN = {
    "theory": {
        "theory": "D_split",
        "sorts": ["Object"],
        "constants": [{"name": "door1", "sort": "Object"}],
        "actions": [{"name": "openIt", "params": ["x"]},
                    {"name": "lockIt", "params": ["x"]}],
        "fluents": [{"name": "Open", "params": ["x"]},
                    {"name": "Locked", "params": ["x"]}],
        "preconditions": {"openIt": "true", "lockIt": "true"},
        "effects": [{"action": "openIt", "fluent": "Open(x)"},
                    {"action": "lockIt", "fluent": "Locked(x)"}],
        "initial": ["~Open(door1)", "~Locked(door1)"],
    },
    "steps": [
        {"op": "ndpabs", "name": "D_split_det",
         "mapping": {"actions": {"act(x)": "openIt(x) | lockIt(x)"}},
         "new_actions": ["act"], "dropped_actions": ["openIt", "lockIt"]},
        {"op": "suppress_params", "name": "D_split_hl", "action": "act"},
    ],
}


def test_run_suppress_params_dependence_surfaces_countermodel(tmp_path, capsys):
    chain = tmp_path / "split_chain.yaml"
    chain.write_text(yaml.safe_dump(SPLIT_CHAIN))
    rc = main(["run", str(chain)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "parameter independence: NO" in out
    assert "ParamDependenceError" in out
    assert "countermodel" in out.lower()


def test_suppress_params_without_ndpabs_is_an_error(tmp_path, capsys):
    chain = {
        "theory": {"theory": "t", "sorts": ["Object"],
                   "actions": [{"name": "a", "params": ["x"]}],
                   "fluents": [{"name": "F", "params": ["x"]}],
                   "preconditions": {"a": "true"}},
        "steps": [{"op": "suppress_params", "name": "x", "action": "a"}],
    }
    path = tmp_path / "bad.yaml"
    path.write_text(yaml.safe_dump(chain))
    rc = main(["run", str(path)])
    assert rc == 2
    assert "error:" in capsys.readouterr().err


def test_unknown_op_is_an_error(tmp_path, capsys):
    bad = {"theory": {"theory": "t", "sorts": ["Object"],
                      "actions": [{"name": "a", "params": ["x"]}],
                      "fluents": [{"name": "F", "params": ["x"]}],
                      "preconditions": {"a": "true"}},
           "steps": [{"op": "bogus", "name": "x"}]}
    path = tmp_path / "bad.yaml"
    path.write_text(yaml.safe_dump(bad))
    rc = main(["run", str(path)])
    assert rc == 2
    assert "error:" in capsys.readouterr().err


# ---------------------------------------------------------------------------
# --out / --simplify / error reporting
# ---------------------------------------------------------------------------

def test_run_out_writes_a_loadable_theory(tmp_path, capsys):
    """The synthesized HL theory can leave the tool and be loaded back in."""
    out = tmp_path / "door_h3.yaml"
    rc = main(["run", str(YAML_DIR / "door_chain.yaml"), "--out", str(out)])
    assert rc == 0
    assert f"[out] wrote door_h3 to {out}" in capsys.readouterr().out
    assert out.exists()

    # ...and `show` reads it back and revalidates it
    rc = main(["show", str(out)])
    assert rc == 0
    shown = capsys.readouterr().out
    assert "validate: OK" in shown
    assert "Accessible" in shown and "Open(" not in shown


def test_show_out_reemits_the_theory(tmp_path, capsys):
    out = tmp_path / "door.yaml"
    rc = main(["show", str(YAML_DIR / "door.yaml"), "-o", str(out)])
    capsys.readouterr()
    assert rc == 0
    assert main(["show", str(out)]) == 0
    assert "validate: OK" in capsys.readouterr().out


def test_simplify_collapses_synthesized_conditions(capsys):
    """Without --simplify a synthesized condition carries tautological residue
    from regression; with it, the condition collapses to the clean form."""
    args = ["run", str(YAML_DIR / "travel_chain.yaml"), "-v"]

    assert main(args) == 0
    verbose = capsys.readouterr().out
    assert main(args + ["--simplify"]) == 0
    simplified = capsys.readouterr().out

    assert "validate: OK" in simplified
    assert len(simplified) < len(verbose)
    # the paper's clean bookHotelRoom precondition, with no leftover disjunction
    assert ("Poss(bookHotelRoom(c, r, h), s) <-> (AvailableHotelRoom(r, h, s) & Hotel(h, s) & "
            "HotelRoom(r, s) & Customer(c, s) & PayMethodAvail(c, h, s))") in simplified
    # without --simplify the same axiom keeps the redundant reward-plan case split
    assert "HasRewardPlan" in verbose.split("Poss(bookHotelRoom")[1].split("\n")[0]


def test_simplify_output_is_still_serializable(tmp_path, capsys):
    out = tmp_path / "simplified.yaml"
    rc = main(["run", str(YAML_DIR / "door_chain.yaml"), "--simplify", "--out", str(out)])
    capsys.readouterr()
    assert rc == 0
    assert main(["show", str(out)]) == 0
    assert "validate: OK" in capsys.readouterr().out


def test_parse_error_is_reported_without_a_traceback(tmp_path, capsys):
    """A typo in a hand-authored theory is a user error, not a crash."""
    bad = {"theory": "t", "sorts": ["Object"],
           "actions": [{"name": "a", "params": ["x"]}],
           "fluents": [{"name": "F", "params": ["x"]}],
           "preconditions": {"a": "Fluent_that_does_not_exist(x)"}}
    path = tmp_path / "typo.yaml"
    path.write_text(yaml.safe_dump(bad))

    rc = main(["show", str(path)])
    err = capsys.readouterr().err
    assert rc == 2
    assert "Traceback" not in err
    assert "Fluent_that_does_not_exist" in err
    assert str(path) in err


def test_chain_step_error_names_the_step(tmp_path, capsys):
    chain = {
        "theory": str(YAML_DIR / "door.yaml"),
        "steps": [
            {"op": "dpabs", "name": "h1",
             "mapping": {"actions": {"enter(x)": "unlock(x); push(x)"}},
             "new_actions": ["enter"], "dropped_actions": ["unlock", "push"]},
            {"op": "add_hl_fluents", "name": "h2",
             "mapping": {"fluents": {"Accessible(x)": "NoSuchFluent(x)"}},
             "new_fluents": ["Accessible"]},
        ],
    }
    path = tmp_path / "chain.yaml"
    path.write_text(yaml.safe_dump(chain))

    rc = main(["run", str(path)])
    err = capsys.readouterr().err
    assert rc == 2
    assert "Traceback" not in err
    assert "step 2 (add_hl_fluents)" in err
    assert "NoSuchFluent" in err


def test_missing_file_is_reported_cleanly(tmp_path, capsys):
    rc = main(["show", str(tmp_path / "nope.yaml")])
    err = capsys.readouterr().err
    assert rc == 2
    assert "no such file" in err
    assert "Traceback" not in err


def test_malformed_yaml_is_reported_cleanly(tmp_path, capsys):
    path = tmp_path / "bad.yaml"
    path.write_text("theory: [unclosed\n")
    rc = main(["show", str(path)])
    err = capsys.readouterr().err
    assert rc == 2
    assert "invalid YAML" in err
    assert "Traceback" not in err


# ---------------------------------------------------------------------------
# The diagnostics of the paper's "Implementation" section, as bundled chains
# ---------------------------------------------------------------------------

def _step_lines(out: str, error: str) -> str:
    return next(line for line in out.splitlines() if error in line)


def test_nonmarkov_chain_is_rejected_with_a_countermodel(capsys):
    # The dropped fluent Hidden is needed to predict the effect of act on Flag.
    rc = main(["run", str(YAML_DIR / "nonmarkov_chain.yaml")])
    out = capsys.readouterr().out
    assert rc == 1
    assert "Markovian (one-step check): NO" in out
    assert "DropFluentError" in out
    assert "countermodel (two LL states" in out
    assert "[final]" not in out


def test_travel_nondet_chain_is_rejected_on_room_availability(capsys):
    # Suppressing bookAccommodation's resolution parameters fails: which room is
    # picked changes the effect on room availability.
    rc = main(["run", str(YAML_DIR / "travel_nondet_chain.yaml")])
    out = capsys.readouterr().out
    assert rc == 1
    assert "-> D_ta05" in out
    assert "parameter independence: NO" in out
    line = _step_lines(out, "ParamDependenceError")
    assert "Available" in line and "Room" in line
    assert "countermodel (two parameter bindings" in out


def test_handle_chain_rejected_exposes_handle_used(capsys):
    rc = main(["run", str(YAML_DIR / "handle_chain_rejected.yaml")])
    out = capsys.readouterr().out
    assert rc == 1
    assert "parameter independence: NO" in out
    assert "HandleUsed" in _step_lines(out, "ParamDependenceError")
    assert "countermodel (two parameter bindings" in out


def test_handle_chain_succeeds_after_dropping_handle_used(capsys):
    # A drop_ll_fluents step without a mapping block uses the identity mapping.
    rc = main(["run", str(YAML_DIR / "handle_chain.yaml")])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Markovian (one-step check): yes" in out
    assert "parameter independence: yes" in out
    assert out.count("validate: OK") == 4   # base + 3 steps
    final = out.split("[final]")[1]
    assert "actions=['open']" in final
    assert "fluents=['Broken', 'Open']" in final
