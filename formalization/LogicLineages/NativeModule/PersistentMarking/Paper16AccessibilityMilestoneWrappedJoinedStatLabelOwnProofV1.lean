module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks

/-! Frozen target SHA-256 878adc662b2d75708b900c31fbe27aef98b029ddc03784dbbb705dfdc49f7d99. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus (Derivation)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralAtomicRawGuardOpenProof (exact_OpenLiteralAtomicRawUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralDualTypedRawProof (dualTypedRaw exact_OpenDualTypedRawEndpoints)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (exact_OpenJoinedAuxiliaryWindow selectedBiAuxCoveredWindow)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelProofV1 (exact_OpenTransparentLabelTypedRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 840000 in
theorem exact_OpenStatLabelOwn : OpenStatLabelOwn := by
  intro s base T V TV M Ann Decl U origin leaves Q Va leaf other O markLeaf lowerLeaf B α Γ
    ctx ty head stored stamp bs es a b q r
  let C := measuredStrictCover V TV M
  let A := selectedBiAuxCoveredWindow s base T V TV M
  let Z := selectedBiAuxWindow s base T V TV M
  let p := root (leafAtAuxiliary leaf)
  let rawFallback := fallback (lambdaFallback other)
  let P := atomicRoot p
  have endpoints (x y : OTerm α) (source : D B Γ (windowAt Q ctx ty x)) (target : D B Γ (windowAt Q ctx ty y)) :
      LabelEndpointReports B Γ Va (coveredMemoWindow C s base T Va) (strictSealedWindow C s base T) ctx ty x y := by
    obtain ⟨lZ,lA⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty x).mp source
    obtain ⟨rZ,rA⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty y).mp target
    exact ⟨andR (exact_OpenCoveredMemoObservations C s base T Va ctx ty x lA),
      andR (exact_OpenCoveredMemoObservations C s base T Va ctx ty y rA),lA,rA,lZ,rZ⟩
  have underlying (x w y : OTerm α)
      (h : D B Γ (programGraph (typedStrictDualRaw C s leaf Ann base base T Va T) (suc z) ![ctx,ty,x,w,y])) :
      D B Γ (programGraph O (suc z) ![x,w,y]) := by
    let tape : Fin 5 → OTerm α := ![ctx,ty,x,w,y]
    have seen := exact_OpenLiteralAtomicRawUnderlying (dualTypedRaw p rawFallback A Z Va) tape h
    obtain ⟨both⟩ := exact_OpenDualTypedRawEndpoints p rawFallback A Z Va ctx ty x w y seen
    obtain ⟨rule⟩ := exact_OpenTypedRaw5 B P (fullLambdaFallback other) A Va α Γ ctx ty x w y
    have opened := Derivation.implicationElimination (Derivation.conjunctionLeft rule)
      (Derivation.conjunctionLeft both)
    exact ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft opened)⟩
  have accepted := exact_OpenTransparentLabelTypedRaw C s Ann Decl Va T T U base base origin leaves
    markLeaf lowerLeaf B α Γ ctx ty head stored stamp bs es
  exact ⟨fun declaration l h => underlying a (rootWitnessTerm (markPayload stamp)) b
      (accepted.1 declaration (endpoints a b l h)),
    fun l h => underlying q (rootWitnessTerm lowerPayload) r (accepted.2 (endpoints q r l h))⟩

#print axioms exact_OpenStatLabelOwn

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnProofV1
