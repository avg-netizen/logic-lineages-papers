module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementDefinitions

/-! Frozen target: bound variables pass the neutral test (row N4, first half, of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`; field 12
`boundNeutral` of Fable C's `SubstitutionRows`, at the bound-variable recognizer
`boundSource = atomSource 1 2` proposed in
`verification/local-fable-trio-2026-11-27/fableC/REMAINING-PREMISES.md`;
`lem:arithmetic-accessibility`; Fable D, 28 November 2026).

`boundSource` is the recognizer of an address shell whose least representative is a node of
tag 1 with two fields (type, index) and whose stored type equals its result field — the tag-1
analogue of `freeSource = atomSource 0 2` and `bottomSource = atomSource 3 1`.

`BoundNeutral`: in any body and context, `atom boundSource x ⊢ atom neutralSource x`. For every
installed window `A`, every `c`, and every `P : StackPrograms` with `P.bound = boundSource`,
this is the field `boundNeutral` of `SubstitutionRows A L₀ U c P`.

Not claimed: the second half `boundStep` (the only direct reduct of a bound variable is a
bottom), which needs a tag-1 front in the raw checker; that carriers with header `(1,2)` satisfy
`boundSource` (that needs the stored-type comparison, i.e. the window leaf at tag 1). -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (atomSource)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (atom)

/-- The bound-variable recognizer: tag 1, two fields, stored type equal to the result field. -/
def boundSource : Program 1 := atomSource 1 2

/-- A recognized bound variable passes the neutral test. -/
def BoundNeutral : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    Nonempty (Derivation body Γ (atom boundSource x)) →
    Nonempty (Derivation body Γ (atom neutralSource x))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2
