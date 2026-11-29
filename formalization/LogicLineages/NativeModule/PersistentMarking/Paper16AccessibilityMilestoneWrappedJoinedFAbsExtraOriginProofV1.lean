module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountMembershipChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOriginChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof

/-! Frozen target SHA-256 af98c53490effb4bcc21f1221e134e0f663b29b810317fcf642b28184dd1c075. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename consGraph)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralCountMembershipChecks (exact_OpenLiteralCountMembershipForward)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_LiteralSingletonMember)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalScratchAppendOriginChecks (exact_OpenScratchAppendOrigin)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginTargetsV1

theorem exact_FAbsExtraOriginFromMappedAppend : FAbsExtraOriginFromMappedAppend := by
  intro B α Γ old singleton joined oldSorted newSorted fresh cell app oldPerm newPerm
  intro β j Δ child keep picked
  let a := old.relabel j
  let b := singleton.relabel j
  let u := fresh.relabel j
  let combined := joined.relabel j
  let x := oldSorted.relabel j
  let y := newSorted.relabel j
  have cons := renameInto cell j Δ keep
  simp only [consGraphRename,zRelabel] at cons
  have splice := renameInto app j Δ keep
  rw [appendRename] at splice
  have permX := renameInto oldPerm j Δ keep
  have permY := renameInto newPerm j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at permX permY
  have belongs := exact_LiteralMemberReverse B β Δ combined y child permY picked
  apply stationaryCases (exact_OpenScratchAppendOrigin B β Δ a b combined child splice belongs)
  · obtain ⟨oldMember⟩ := exact_OpenLiteralCountMembershipForward B β (memberGraph a child :: Δ) a x child
      (wk permX) hyp
    exact ⟨orLeft oldMember⟩
  · obtain ⟨same⟩ := exact_LiteralSingletonMember B β (memberGraph b child :: Δ) b u child
      (wk cons) hyp
    exact ⟨orRight same⟩

#print axioms exact_FAbsExtraOriginFromMappedAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginProofV1
