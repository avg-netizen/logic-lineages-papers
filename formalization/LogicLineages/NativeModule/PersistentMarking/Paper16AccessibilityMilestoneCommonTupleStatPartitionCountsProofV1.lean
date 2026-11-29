module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthPermutationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthAppendProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen d820fa2983e894fc9728524604431d8fbf811c6f06c7314b9426d97221c25654. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans congSuc symm)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthPermutationProofV1 (exact_OpenPoolLengthPermutation)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthAppendProofV1 (exact_OpenPoolLengthAppend)
open Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenPartitionCountSum : OpenPartitionCountSum := by
  intro B α Γ source joined front tail n f t perm appended sourceCount frontCount tailCount
  apply programCases poolLength ![joined] _
  intro β j Δ count keep report
  rw [eqnRelabel,addRelabel]
  rw [unaryInputsRename] at report
  have p := renameInto perm j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at p
  have a := renameInto appended j Δ keep
  simp only [NumberedWindowInternalScratchAppendOpenTargets.appendGraph,programRename,binaryInputsRename] at a
  have s := renameInto sourceCount j Δ keep
  have l := renameInto frontCount j Δ keep
  have r := renameInto tailCount j Δ keep
  rw [unaryRename] at s l r
  obtain ⟨same⟩ := exact_OpenPoolLengthPermutation B β Δ (source.relabel j) (joined.relabel j)
    (n.relabel j) count p s report
  obtain ⟨sum⟩ := exact_OpenPoolLengthAppend B β Δ (front.relabel j) (tail.relabel j)
    (joined.relabel j) (f.relabel j) (t.relabel j) count a l r report
  exact ⟨trans same sum⟩

theorem exact_OpenPartitionCountBounds : OpenPartitionCountBounds := by
  intro B α Γ source target left right kept removed added ns nt nk nr na cap
    sourcePerm targetPerm sourceAppend targetAppend cs ct ck cr ca bs bt
  obtain ⟨sourceSum⟩ := exact_OpenPartitionCountSum B α Γ source left kept removed ns nk nr
    sourcePerm sourceAppend cs ck cr
  obtain ⟨targetSum⟩ := exact_OpenPartitionCountSum B α Γ target right kept added nt nk na
    targetPerm targetAppend ct ck ca
  obtain ⟨first⟩ := leftWeakAdd (body := B) (Gamma := Γ) nk nr
  obtain ⟨second⟩ := rightWeakAdd (body := B) (Gamma := Γ) nk nr
  obtain ⟨third⟩ := rightWeakAdd (body := B) (Gamma := Γ) nk na
  have smallK := weakTrans nk ns cap ⟨orderRight _ (congSuc (symm sourceSum)) first⟩ bs
  have smallR := weakTrans nr ns cap ⟨orderRight _ (congSuc (symm sourceSum)) second⟩ bs
  have smallA := weakTrans na nt cap ⟨orderRight _ (congSuc (symm targetSum)) third⟩ bt
  obtain ⟨smallK⟩ := smallK
  obtain ⟨smallR⟩ := smallR
  obtain ⟨smallA⟩ := smallA
  exact ⟨Derivation.conjunctionIntroduction smallK (Derivation.conjunctionIntroduction smallR smallA)⟩
#print axioms exact_OpenPartitionCountSum
#print axioms exact_OpenPartitionCountBounds
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1
