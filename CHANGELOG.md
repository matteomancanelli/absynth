# Changelog

All notable changes to Absynth are listed here. Versions follow
[semantic versioning](https://semver.org/).

## [0.1.0] - 2026-12-15

First release, the artefact of the AAAI 2027 paper *Incremental Generation of
Action Theory Abstractions*. Requires sitkit 0.1.0.

- The abstraction operations of the paper: DPabs (Thm 4), AddHLfluents (Thm 5),
  DropLLfluents (Thm 6), and the abstraction of nondeterministic programs:
  Determinize with DPabs, the parameter-independence check and SuppressParams
  (Thm 8 and 9). Each step discharges the side conditions of its theorem with Z3
  and reports a countermodel when it cannot yield a sound abstraction.
- The optional simplification pass modulo the background theory.
- The `absynth` command: `show` a theory, `run` a chain of steps written in YAML.
- Examples: the door, travel (accommodation) and nondeterministic-door chains of
  the paper, and the chains for the diagnostics it describes.
- `repro/`: scripts that reproduce the evaluation of the paper (Table 1, the 56
  single-door checks, the diagnostics, scalability). See `repro/README.md`.

[0.1.0]: https://github.com/matteomancanelli/absynth/releases/tag/v0.1.0
