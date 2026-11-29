module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnCallsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof

/-! Frozen target SHA-256 3642f2232f45e60b0c516240c15fe837a5c20a7ae0b6f192c97c4a9f8a597c64. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnCallsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtIntroNonRoot neverRoot)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsProofV1 (exact_OpenStatChildCalls)
open Paper16AccessibilityMilestoneWrappedJoinedStatOwnCallsTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenStatOwnCalls : OpenStatOwnCalls := by
  intro S K s base T V TV M cv i leaf other C W L Hraw Qc Q old middle P B α Γ
    ctx ty q w r x y goodCtx goodType selected nonroot run
  let test := compiledStat S K C i W L (statChildPath i cv TV middle L) permutation Qc
  have raw := exact_OpenRebuildLambdaChildRaw s base T V TV M leaf other ctx ty q w r
    selected.sourceWindow selected.targetWindow run
  have wrapped := exact_ExtIntroNonRoot S K C cv TV i W L Hraw Qc old B α Γ ctx ty q w r raw nonroot
  have actual : D B Γ (programGraph (statRaw cv TV test middle) (suc z) ![ctx,ty,q,w,r]) := by
    simpa only [constructorExt,test,middle] using wrapped
  exact exact_OpenStatChildCalls i cv TV test middle L B α Γ ctx ty q w r x y goodCtx goodType
    selected.targetScalar selected.sourceLeast selected.targetLeast (neverRoot 4 1 ctx ty q w r nonroot) actual

#print axioms exact_OpenStatOwnCalls

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnCallsProofV1
