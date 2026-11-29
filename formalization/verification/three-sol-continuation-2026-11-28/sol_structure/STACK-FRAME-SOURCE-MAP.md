# Addressed stack frame source map

The extended lexical environment under the original structural-induction
paragraph is represented by an ordered sparse record of the source context,
the target context, and the actual ordered binder cells. Its push checks
the argument's physical type and target context, and uses the old source
context to build the new one. The empty case starts from the given argument's
actual context. The exact formulas are the physical push and the same
original least run, with scope information retained through proof-level reads.

This separate presentation preserves the earlier checked bare-stack code.
It uses the bare cells as the input of the already selected raw substitution
program. The explicit contexts remove the need for a reflection theorem for
an opaque numerical context-extension compiler output.
