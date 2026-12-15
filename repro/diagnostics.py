"""The diagnostics described in the paper's evaluation ("Rejected steps come with
useful diagnostics"), run with ``absynth run`` on the bundled chains.

    python -m repro.diagnostics

* ``nonmarkov_chain.yaml``: a deliberately flawed proposal that drops a fluent
  needed to predict an effect; rejected with a countermodel (exit status 1).
* ``travel_nondet_chain.yaml``: a deliberately flawed proposal that suppresses
  parameters affecting room availability; rejected with a countermodel.
* ``handle_chain_rejected.yaml``: the door with two opening methods, of which
  only one sets ``HandleUsed``; suppressing the choice of method is rejected and
  the countermodel exposes ``HandleUsed``.
* ``handle_chain.yaml``: the revision, which drops ``HandleUsed`` by state
  abstraction first; suppression then succeeds (exit status 0).

Saves the output of each run to ``diagnostics/<chain>.txt`` and writes
``diagnostics.json`` to the output folder.
"""

from __future__ import annotations

import argparse
import contextlib
import io

from repro.common import EXAMPLES, results_dir, write_environment, write_json

# chain file, expected exit status, text expected in the output
CHAINS = [
    ("nonmarkov_chain.yaml", 1, "Markovian (one-step check): NO"),
    ("travel_nondet_chain.yaml", 1, "ParamDependenceError: the effect on Available"),
    ("handle_chain_rejected.yaml", 1, "ParamDependenceError: the effect on HandleUsed"),
    ("handle_chain.yaml", 0, "parameter independence: yes"),
]


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", help="output folder (default repro/results/<today>)")
    args = parser.parse_args(argv)
    out = results_dir(args.out)
    write_environment(out)
    (out / "diagnostics").mkdir(exist_ok=True)

    from absynth.cli import main as absynth

    results = []
    for chain, expected_status, expected_text in CHAINS:
        buffer = io.StringIO()
        with contextlib.redirect_stdout(buffer):
            status = absynth(["run", str(EXAMPLES / chain)])
        text = buffer.getvalue()
        (out / "diagnostics" / f"{chain[:-5]}.txt").write_text(text, encoding="utf-8")
        ok = status == expected_status and expected_text in text
        results.append({"chain": chain, "command": f"absynth run examples/yaml/{chain}",
                        "exit_status": status, "expected_exit_status": expected_status,
                        "expected_text": expected_text, "as_expected": ok})
        print(f"{chain:<28} exit={status} (expected {expected_status})  "
              f"{'ok' if ok else 'UNEXPECTED'}")

    write_json(out / "diagnostics.json", results)
    print(f"wrote {out / 'diagnostics.json'}")
    return 0 if all(r["as_expected"] for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
