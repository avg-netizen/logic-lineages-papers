module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneCommonTupleFAbsRawTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
  (exact_OpenStrictDualSelectedRootLeaf exact_OpenHeadFrontUnderlying)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaProofV1 (exact_FAbsLiteralBeta)

private theorem betaLeafAtFive (Va : Program 1) (U : Program 2) (leaves : Nat → Program 3) :
    withBetaLeaf Va U leaves 5 = leaves 5 := by rfl

attribute [local irreducible] constructorExt typedStrictDualRaw guardedRaw strictDualRaw
  withBetaLeaf headFrontLeaf fAbsClosedFrontLeaf matrixBetaAt

set_option maxHeartbeats 250000 in
theorem exact_OpenWrappedFAbsLeaf : OpenWrappedFAbsLeaf := by
  intro S K W A C s Va Ann H leaves rawBase base rawT V T window Qr
    front leaf old rawEq B α Γ ctx ty q w r payload checked witness
  rw [rawEq] at checked
  have oldRun : D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) :=
    exact_ExtErase S K C A.contextGuard A.typeGuard A.scalar window A.least
      (NumberedWindowInternalFreshProbeParsedTyped.chosenH A.probes W) Qr old B α Γ ctx ty q w r checked
  dsimp only [old,typedStrictDualRaw] at oldRun
  have selected := exact_OpenStrictDualSelectedRootLeaf C s leaf
    (lambdaFallback (headOther (typedConstructorFrames Ann))) rawBase base rawT V T
    B α Γ ctx ty q w r 5 [] (by decide) witness oldRun
  have leafFive : leaf 5 = headFrontLeaf front 5 :=
    betaLeafAtFive Va (matrixBetaAt Va H) (headFrontLeaf front)
  rw [leafFive] at selected
  exact exact_OpenHeadFrontUnderlying front 5 B α Γ ![q,payload,r] (by decide) selected

set_option maxHeartbeats 250000 in
theorem exact_OpenWrappedFAbsBeta : OpenWrappedFAbsBeta := by
  intro S K W A C s Va Ann H leaves rawBase base rawT V T window Qr
    front leaf old rawEq B α Γ ctx ty f dom cod label bs extras w r arg goal q payload
    sourceZero typedArg checked witness finish
  have accepted := exact_OpenWrappedFAbsLeaf S K W A C s Va Ann H leaves rawBase base
    rawT V T window Qr rawEq B α Γ ctx ty q w r checked witness
  exact exact_FAbsLiteralBeta Va H (Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1.labelFrontLeaf leaves)
    B α Γ f dom cod label bs extras payload r arg goal sourceZero typedArg accepted finish

#print axioms exact_OpenWrappedFAbsLeaf
#print axioms exact_OpenWrappedFAbsBeta

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawProofV1
