module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastKeeps)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_HeadFromHeader)

attribute [local irreducible] programGraph

theorem exact_MappedConstructorHead : MappedConstructorHead := by
  intro S K W A s C Q Base c leastEq shapes α Γ y ctx ty raw dst tag allowed source selected address carrier
  let B := sourceBody A.presentation c
  rw [leastEq,memoFilteredLeast] at selected
  obtain ⟨leastAndAtom⟩ := exact_OpenAtomicLeastReport _ ctx ty raw dst selected
  have target := exact_OpenLiteralHeaderLeastKeeps _ ctx ty raw dst (numeral tag)
    ⟨Derivation.conjunctionLeft leastAndAtom⟩ source
  apply shapes α Γ y _ carrier
  intro seen arity layoutOk β j Δ context result key fields keep addressed _ _ header _ _ physical
  have old := renameInto address j Δ keep
  rw [addressReportRename] at old
  obtain ⟨known⟩ := old
  obtain ⟨observed⟩ := addressed
  have before := Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight known))
  have after := Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight observed))
  have same := valueUnique rawLeast (dst.relabel j) key ![y.relabel j] ⟨before⟩ ⟨after⟩
  have stayed := renameInto target j Δ keep
  change Nonempty (Derivation B Δ ((unary cellHead (numeral tag) dst).relabel j)) at stayed
  simp only [unaryRename,numeralRename] at stayed
  have sourceTag := headTransport cellHead (numeral tag) (dst.relabel j) key ![] same stayed
  obtain ⟨cell⟩ := canonicalCell (body:=B) (Γ:=Δ) (numeral seen) (packedBody fields)
  obtain ⟨encoded⟩ := physical
  have seenTag := headTransport cellHead (numeral seen) (rawCons (numeral seen) (packedBody fields)) key ![]
    ⟨symm encoded⟩ ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  rw [atomRename]
  by_cases picked : tag = seen
  · subst seen
    have usable : (tag,arity) ∈ ([(4,2),(5,5)] : List (Nat×Nat)) := by
      rcases allowed with rfl | rfl <;> simpa [layout] using layoutOk
    exact exact_HeadFromHeader B β Δ (y.relabel j) key tag arity usable ⟨after⟩ header
  · obtain ⟨impossible⟩ := valueUnique cellHead (numeral tag) (numeral seen) ![key] sourceTag seenTag
    exact ⟨Derivation.explosion (numeralNeApply tag seen picked impossible)⟩

#print axioms exact_MappedConstructorHead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadProofV1
