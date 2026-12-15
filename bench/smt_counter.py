"""Non-invasive SMT-call instrumentation for sitkit.

Monkeypatches the three cost centers so a region of work can be metered:
  * ``z3.Solver.check()``     -- the atomic "SMT call"; every is_valid / is_sat /
                                entails / equivalent / _simp_ctx / gate bottoms out here.
  * ``z3.Tactic("qe")(...)``  -- quantifier-elimination invocations (separate solver work).
  * ``Z3Encoder.encode(...)`` -- AST->Z3 translations; re-run on *every* _solver call,
                                so this count grows with the background theory's size.

Usage::

    from bench.smt_counter import Meter
    with Meter("label") as m:
        ... run some ops ...
    print(m.report())

Meters nest; each active meter on the stack is incremented, so an outer meter sees
the sum of its inner regions. Patching is installed on the outermost enter and
removed on the outermost exit.
"""
from __future__ import annotations
import time
import z3
from sitkit.smt.encoder import Z3Encoder

_orig_check = z3.Solver.check
_orig_encode = Z3Encoder.encode
_orig_tactic_call = z3.Tactic.__call__
_orig_tactic_init = z3.Tactic.__init__


class Meter:
    _stack: list["Meter"] = []

    def __init__(self, label: str = ""):
        self.label = label
        self.checks = 0
        self.encodes = 0
        self.qe = 0
        self.t = 0.0

    def __enter__(self):
        Meter._stack.append(self)
        self._patch()
        self._t0 = time.perf_counter()
        return self

    def __exit__(self, *exc):
        self.t = time.perf_counter() - self._t0
        Meter._stack.pop()
        if not Meter._stack:
            self._unpatch()

    @classmethod
    def _patch(cls):
        if getattr(z3.Solver.check, "_metered", False):
            return

        def check(self, *args, **kw):
            for m in Meter._stack:
                m.checks += 1
            return _orig_check(self, *args, **kw)
        check._metered = True

        def encode(self, f):
            for m in Meter._stack:
                m.encodes += 1
            return _orig_encode(self, f)

        def tactic_init(self, name, *args, **kw):
            _orig_tactic_init(self, name, *args, **kw)
            self._meter_name = name

        def tactic_call(self, *args, **kw):
            if getattr(self, "_meter_name", "") in ("qe", "qe2"):
                for m in Meter._stack:
                    m.qe += 1
            return _orig_tactic_call(self, *args, **kw)

        z3.Solver.check = check
        Z3Encoder.encode = encode
        z3.Tactic.__init__ = tactic_init
        z3.Tactic.__call__ = tactic_call

    @classmethod
    def _unpatch(cls):
        z3.Solver.check = _orig_check
        Z3Encoder.encode = _orig_encode
        z3.Tactic.__init__ = _orig_tactic_init
        z3.Tactic.__call__ = _orig_tactic_call

    def report(self) -> str:
        return (f"{self.label:<28} checks={self.checks:>7,}  encodes={self.encodes:>8,}  "
                f"qe={self.qe:>4}  time={self.t:6.2f}s")
