# Note on this run

Full run of `python -m repro.run_all` on 2026-12-15, whose numbers are in the
paper. `run_all.log` is its output.

After the run, the definition of *Nodes* (`sitkit.sitcalc.metrics.bat_size`)
was changed to leave out effect axioms, which are not part of a basic action
theory. Node counts are deterministic, so only they were recomputed, with
`python -m repro.table1 --quick` and `python -m repro.scalability`, and written
into `table1.json`, `table1.csv`, `scalability.json`, `scalability.csv` and
`summary.md`. Times, checks and every other value are those of the full run.
