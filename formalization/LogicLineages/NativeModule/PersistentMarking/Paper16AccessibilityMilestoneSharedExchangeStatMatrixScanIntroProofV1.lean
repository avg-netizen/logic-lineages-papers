module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen target SHA-256 769c35c4ddc607f036e7291b4b3c7e3fa410e0ebd700839b0e98a743e75ec88b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixScanIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroProofV1 (exact_OpenStatMarkPairFromPrefix)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialProofV1 (exact_OpenStatMatrixTrialImages)
open Paper16AccessibilityMilestoneSharedExchangeStatScanIntroTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatScanIntroProofV1
  (exact_OpenSomeStatRemovedIntro exact_OpenAllStatRemovedIntro)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (someStatRemoved)

attribute [local irreducible] programGraph

theorem exact_OpenStatMatrixScanIntro : OpenStatMatrixScanIntro := by
  intro Decl M B α Γ arg depth added removed mappedAdded mappedRemoved F original mappedA mappedR
  let p := statMarkPair Decl
  apply exact_OpenAllStatRemovedIntro p B α Γ mappedAdded mappedRemoved
  intro β j Δ child keep member
  let a := arg.relabel j
  let d := depth.relabel j
  let srcAdds := added.relabel j
  let srcRemoves := removed.relabel j
  let adds := mappedAdded.relabel j
  let removes := mappedRemoved.relabel j
  let goal := programGraph (someStatRemoved p) (suc z) ![child,removes]
  have old := renameInto original j Δ keep
  rw [programRename,binaryInputsRename,sucRelabel,zRelabel] at old
  have afterAdded := renameInto mappedA j Δ keep
  rw [programRename,tripleInputsRename] at afterAdded
  have afterRemoved := renameInto mappedR j Δ keep
  rw [programRename,tripleInputsRename] at afterRemoved
  apply exact_OpenStatMatrixTrialImages Decl M B β Δ a d srcAdds srcRemoves adds removes
    child goal old afterAdded afterRemoved member
  intro γ k Ω owner binders terminalOwner terminalAdded keepMore ownerMember ownerWrap addedWrap terminal
  have checked := exact_OpenStatMarkPairFromPrefix Decl B γ Ω binders owner (child.relabel k)
    terminalOwner terminalAdded ownerWrap addedWrap terminal
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  exact exact_OpenSomeStatRemovedIntro p B γ Ω (removes.relabel k) owner (child.relabel k)
    ownerMember checked

#print axioms exact_OpenStatMatrixScanIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixScanIntroProofV1
