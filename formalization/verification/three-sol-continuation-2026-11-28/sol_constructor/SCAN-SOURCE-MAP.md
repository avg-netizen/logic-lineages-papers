# Bounded multiset certificate selection

The original (L) comparator's base and extra decreases must use the
exact direct-multiset checker. `scanWitness` in the frozen order target
uses primitive recursion to select the last accepting certificate
encountered before its fuel. These targets state its arithmetic
acceptance at the current candidate, retention of a verified selection
at each later step, and completeness whenever the exact appropriate
certificate is below the selected fuel. A separate per-rule theorem
must establish a bound for its explicit witness from its original tapes.
