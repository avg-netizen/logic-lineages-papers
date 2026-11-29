# Explicit canonical witnesses for finite labels

The frozen target `ConstructorRuleRowsLowerPathTargetsV2` has SHA-256
`a905c1ce61d022b37354272dbe8a2123741dd39b10be753834f58df9422ebeb4`.
V1 is preserved with its initial reserved-word binder. The recursion
matches the existing one-label finite chain
(`NumberedWindowMarkPathFiniteProof.lean`, SHA-256
`97f8a50e7b1df3f2762ace578434fe15313d4b9915c4b070afed7c97a5bb04df`)
and computes each canonical address and each literal root witness
from the exact source. The actual class
walk checker used is `NumberedWindowClassPathWitnessBits.lean`
(`1e93c75a06ec85d76df7e45edae6397089c4d0f3248e55b4ca9ee913041d4186`).

`ConstructorRuleRowsLowerPathFuelTargetsV1` has SHA-256
`ab351db9488ce4893d8b9b7e687f2af681746b77ed7c0fb2739005bb354d5ecd`.
The fuel AST iterates the actual sparse field emitter over the
encoded maximum of a literal lower class hop. The count is the
known class-hop count, and the raw cap is enough because each
original lower code and its actual least are bounded by the source.
