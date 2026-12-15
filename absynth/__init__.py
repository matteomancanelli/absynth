"""Absynth: Synthesis of Abstractions of Basic Action Theories.

Incremental construction of abstractions of basic action theories in the
situation calculus, as in B. Banihashemi, Y. Lespérance, Y. Liu, M. Mancanelli,
"Incremental Generation of Action Theory Abstractions", AAAI 2027 ("the paper"
in this package), on top of
the sitkit core. Modules: dpabs, add_hl_fluents, drop_ll_fluents, nondet,
simplify_pass, cli. RefinementMapping and compose are re-exported from sitkit.
"""

__version__ = "0.1.0"

from sitkit.abstraction.mapping import RefinementMapping, compose
from .dpabs import (
    dpabs,
    synthesize_precondition,
    synthesize_effects,
    primitive_action_names,
    affected_fluents,
)

__all__ = [
    "RefinementMapping",
    "compose",
    "dpabs",
    "synthesize_precondition",
    "synthesize_effects",
    "primitive_action_names",
    "affected_fluents",
]
