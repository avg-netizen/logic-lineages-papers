module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEmptyOlderTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

/-! The original empty-stack graph after popping the actual cursor.
Frozen target SHA-256 `bb34763f18c90ce923f04816c463d490ee9a3de93141107f653e60ab69fcb8ed`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEmptyOlderProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorEmptyProofV1 (exact_CursorSeedEmpty)
open Paper16AccessibilityMilestoneStructuralStackCursorProofV1 (exact_CursorSeedOlder)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameEmptyOlderTargetsV1
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstancePositive exact_FrameInstanceReports)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackIdentity stackGuard)

attribute [local irreducible] programGraph

theorem exact_FramedEmptyOlder : FramedEmptyOlder := by
  intro scalar least seed B α Γ entryTy u dst ty idx b w wContext wType wRaw src bare e raw core
    bound out self accepted
  let pred := addressTerm dst ty raw
  have atEmpty := (exact_CursorSeedEmpty seed B α Γ ty idx raw).mpr ⟨refl raw⟩
  have selected := (exact_CursorSeedOlder seed B α Γ entryTy u z ty idx raw).mpr atEmpty
  have full := (exact_FrameInstancePositive scalar core B α Γ src dst bare b w).mp accepted
  obtain ⟨_,dstEq,typeEq,actual⟩ := (exact_FrameInstanceReports least (cursorSeed seed) B α Γ
    src dst bare b w src wContext ty wType _ wRaw raw bound out selected).mp full.1
  have sameRaw := (valueUnique least (suc wRaw) (suc raw) ![dst,ty,raw] actual self).map cancelSuc
  have same := rebuildAddress w wContext wType wRaw dst ty raw out (dstEq.map symm) (typeEq.map symm) sameRaw
  let xs : Fin 3 → OTerm α := ![z,pred,w]
  have identity : G B Γ stackIdentity (suc z) xs := by
    apply compositionValue equalityTest ![.projection 1,.projection 2] (suc z) xs ![pred,w]
      (equalityOfEqual pred w (same.map symm))
    intro j
    exact Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue 2 xs) (fun i => Fin.elim0 i)) j
  exact zeroBranchIntro (.projection 0) stackIdentity (conjunction core (stackGuard scalar))
    (suc z) xs (projectionValue 0 xs) identity

#print axioms exact_FramedEmptyOlder

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEmptyOlderProofV1
