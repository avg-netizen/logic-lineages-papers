module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof

/-! Frozen target SHA-256 d39f12be3dd54ee98ffd7ce91eaa2d81bf9dca22d6150552edda4c358d77d245. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonProofV1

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
open Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonProofV1 (exact_OpenStatChildSingleton)
open Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenStatOwnSingleton : OpenStatOwnSingleton := by
  intro S K s base T V TV M cv i leaf other C W L Hraw Qc Q old middle P B α Γ
    ctx ty q w r x y goodCtx goodType selected nonroot run
  let test := compiledStat S K C i W L (statChildPath i cv TV middle L) permutation Qc
  have raw := exact_OpenRebuildLambdaChildRaw s base T V TV M leaf other ctx ty q w r
    selected.sourceWindow selected.targetWindow run
  have wrapped := exact_ExtIntroNonRoot S K C cv TV i W L Hraw Qc old B α Γ ctx ty q w r raw nonroot
  have actual : D B Γ (programGraph (statRaw cv TV test middle) (suc z) ![ctx,ty,q,w,r]) := by
    simpa only [constructorExt,test,middle] using wrapped
  exact exact_OpenStatChildSingleton i cv TV test middle L B α Γ ctx ty q w r x y goodCtx goodType
    selected.targetScalar selected.sourceLeast selected.targetLeast (neverRoot 4 1 ctx ty q w r nonroot) actual

#print axioms exact_OpenStatOwnSingleton

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonProofV1
