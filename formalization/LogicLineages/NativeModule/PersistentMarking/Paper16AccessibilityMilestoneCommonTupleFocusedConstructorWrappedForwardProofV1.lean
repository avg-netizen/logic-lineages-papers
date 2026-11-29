module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorWrappedForwardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks

/-! Frozen target SHA-256 94e51f3351fef8efa2309ebb925c1a48760a14706d394597da318155130c8340. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorWrappedForwardProofV1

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
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardProofV1
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorWrappedForwardTargetsV1 (slotWitnessTag)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorOwnForwardTargetsV1 (focusedConstructorFallback)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase exact_ExtIntroNonRoot)
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorWrappedForwardTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenFocusedConstructorLiteralWrappedRaw : OpenFocusedConstructorLiteralWrappedRaw := by
  intro S K s base T V TV M cv i leaf focusProgram C W L Hraw Qc other Q old wrapped B α Γ
    numbered extras ctx ty childCtx childTy head written stamp fixed first last position a child b q r w accepted focus left right
  let p := root (leafAtAuxiliary leaf)
  let fallbackOld := fallback (lambdaFallback other)
  let P := atomicRoot p
  let A := selectedBiAuxCoveredWindow s base T V TV M
  let Z := selectedBiAuxWindow s base T V TV M
  let Va := unitAuxSyntax V TV
  let originalTape : Fin 5 → OTerm α := ![childCtx,childTy,a,child,b]
  have raw := exact_ExtErase S K C cv TV i W L Hraw Qc old B α Γ childCtx childTy a child b accepted
  have oldRead := exact_OpenLiteralAtomicRawUnderlying (dualTypedRaw p fallbackOld A Z Va) originalTape raw
  obtain ⟨both⟩ := exact_OpenDualTypedRawEndpoints p fallbackOld A Z Va childCtx childTy a child b oldRead
  obtain ⟨codec⟩ := exact_OpenTypedRaw5 B P (fullLambdaFallback other) A Va α Γ childCtx childTy a child b
  have openRun := Derivation.implicationElimination (Derivation.conjunctionLeft codec)
    (Derivation.conjunctionLeft both)
  have own : D B Γ (bit (ownRun P (fullLambdaFallback other)) ![a,child,b]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft openRun)⟩
  have lifted : D B Γ (bit (ownRun P (fullLambdaFallback other)) ![q,w,r]) := by
    cases numbered with
    | false =>
      simpa [q,r,w,slotParent,slotWitnessTag,other,focusedConstructorFallback,bit] using
        exact_OpenFocusedOrdinaryContextOwnForward focusProgram P B α Γ head first last position a child b z focus own
    | true =>
      cases extras with
      | false =>
        simpa [q,r,w,slotParent,slotWitnessTag,other,focusedConstructorFallback,bit] using
          exact_OpenFocusedNumberedBaseContextOwnForward focusProgram P B α Γ head written stamp fixed first last position a child b z focus own
      | true =>
        simpa [q,r,w,slotParent,slotWitnessTag,other,focusedConstructorFallback,bit] using
          exact_OpenFocusedNumberedExtraContextOwnForward focusProgram P B α Γ head written stamp fixed first last position a child b z focus own
  have original := exact_OpenRebuildLambdaChildRaw s base T V TV M leaf other ctx ty q w r left right lifted
  let tape : Fin 3 → OTerm α := ![q,w,r]
  have tagPositive : slotWitnessTag numbered extras ≠ 0 := by
    cases numbered <;> cases extras <;> decide
  have noRoot : D B Γ (programGraph rootTest z tape) :=
    onTape (nodeGood (literal 1 0) 1) 1 z tape
      (exact_OpenLiteralOtherTag 0 (slotWitnessTag numbered extras) 1 [position,child] tagPositive)
  exact exact_ExtIntroNonRoot S K C cv TV i W L Hraw Qc old B α Γ ctx ty q w r original noRoot

#print axioms exact_OpenFocusedConstructorLiteralWrappedRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorWrappedForwardProofV1
