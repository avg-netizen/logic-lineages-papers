module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks

/-! Frozen target SHA-256 f3f5fc8f96561af3cf0866e470f1a624aee1834e5031954c2ccc600ae91a7cb7. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus (Derivation)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAtomicRawGuardOpenProof (exact_OpenLiteralAtomicRawUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralDualTypedRawProof (dualTypedRaw exact_OpenDualTypedRawEndpoints)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (selectedBiAuxCoveredWindow)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback lambdaWitnessTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxWindow)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawTick (rootTest)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1 (exact_OpenLambdaOwnForward)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase exact_ExtIntroNonRoot)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenStatLambdaWrappedRaw : OpenStatLambdaWrappedRaw := by
  intro S K s base T V TV M cv i leaf other C W L Hraw Qc Q old wrapped B α Γ
    ctx ty childCtx childTy binder a w b child left right
  let p := root (leafAtAuxiliary leaf)
  let fallbackOld := fallback (lambdaFallback other)
  let P := atomicRoot p
  let A := selectedBiAuxCoveredWindow s base T V TV M
  let Z := selectedBiAuxWindow s base T V TV M
  let Va := unitAuxSyntax V TV
  let originalTape : Fin 5 → OTerm α := ![childCtx,childTy,a,w,b]
  have raw := exact_ExtErase S K C cv TV i W L Hraw Qc old B α Γ childCtx childTy a w b child
  have oldRead := exact_OpenLiteralAtomicRawUnderlying (dualTypedRaw p fallbackOld A Z Va) originalTape raw
  obtain ⟨both⟩ := exact_OpenDualTypedRawEndpoints p fallbackOld A Z Va childCtx childTy a w b oldRead
  obtain ⟨codec⟩ := exact_OpenTypedRaw5 B P (fullLambdaFallback other) A Va α Γ childCtx childTy a w b
  have openRun := Derivation.implicationElimination (Derivation.conjunctionLeft codec)
    (Derivation.conjunctionLeft both)
  have own : D B Γ (bit (ownRun P (fullLambdaFallback other)) ![a,w,b]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft openRun)⟩
  have lifted := exact_OpenLambdaOwnForward P other B α Γ binder a w b z own
  let q := rawLambdaTerm binder a
  let r := rawLambdaTerm binder b
  let cert := lambdaWitnessTerm w
  have original := exact_OpenRebuildLambdaChildRaw s base T V TV M leaf other ctx ty q cert r left right lifted
  let tape : Fin 3 → OTerm α := ![q,cert,r]
  have noRoot : D B Γ (programGraph rootTest z tape) :=
    onTape (nodeGood (literal 1 0) 1) 1 z tape
      (exact_OpenLiteralOtherTag 0 1 1 [w] (by decide))
  exact exact_ExtIntroNonRoot S K C cv TV i W L Hraw Qc old B α Γ ctx ty q cert r original noRoot

#print axioms exact_OpenStatLambdaWrappedRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftProofV1
