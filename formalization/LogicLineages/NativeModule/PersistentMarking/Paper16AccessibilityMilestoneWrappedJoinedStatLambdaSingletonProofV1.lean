module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 ed82c0ad0cb3f043b3006dbd4776f5938ae3784869f35404f5b4c7d779deda7b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (neverRoot)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonProofV1 (exact_OpenStatChildSingleton)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftProofV1 (exact_OpenStatLambdaWrappedRaw)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 510000 in
theorem exact_OpenStatLambdaSingleton : OpenStatLambdaSingleton := by
  intro S K s base T V TV M cv i leaf other C W L Hraw Qc Q old wrapped middle B α Γ
    ctx ty childCtx childTy binder a w b x y q r cert goodCtx goodTy ends child
  let test := compiledStat S K C i W L (statChildPath i cv TV middle L) permutation Qc
  let tape : Fin 3 → OTerm α := ![q,cert,r]
  have notRoot : D B Γ (programGraph rootTest z tape) :=
    onTape (nodeGood (literal 1 0) 1) 1 z tape
      (exact_OpenLiteralOtherTag 0 1 1 [w] (by decide))
  have noStat := neverRoot (B := B) (Γ := Γ) 4 1 ctx ty q cert r notRoot
  have lifted := exact_OpenStatLambdaWrappedRaw S K s base T V TV M cv i leaf other C W L Hraw Qc
    B α Γ ctx ty childCtx childTy binder a w b child ends.sourceWindow ends.targetWindow
  have physical : D B Γ (programGraph (statRaw cv TV test middle) (suc z) ![ctx,ty,q,cert,r]) := by
    simpa only [test,middle,constructorExt,q,r,cert] using lifted
  exact exact_OpenStatChildSingleton i cv TV test middle L B α Γ ctx ty q cert r x y goodCtx goodTy
    ends.targetScalar ends.sourceLeast ends.targetLeast noStat physical

#print axioms exact_OpenStatLambdaSingleton

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonProofV1
