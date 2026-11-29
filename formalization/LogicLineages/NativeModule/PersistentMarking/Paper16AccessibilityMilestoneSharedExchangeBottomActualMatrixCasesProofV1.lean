module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomActualMatrixCasesTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomMatrixCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomActualMatrixCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeBottomActualMatrixCasesTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem endpointBundle (s : Settings) (base : Program 2) (T V TV M : Program 1) (ctx ty p q : OTerm α)
    (a : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty p))
    (b : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty q)) :
    let C := measuredStrictCover V TV M
    let Va := unitAuxSyntax V TV
    LabelEndpointReports B Γ Va (coveredMemoWindow C s base T Va) (strictSealedWindow C s base T) ctx ty p q := by
  intro C Va
  obtain ⟨aS,aC⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty p).mp a
  obtain ⟨bS,bC⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty q).mp b
  exact ⟨(exact_OpenCoveredMemoObservations C s base T Va ctx ty p aC).map Derivation.conjunctionRight,
    (exact_OpenCoveredMemoObservations C s base T Va ctx ty q bC).map Derivation.conjunctionRight,aC,bC,aS,bS⟩

open Paper16AccessibilityMilestoneSharedExchangeBottomMatrixCasesProofV1 (exact_OpenBottomMatrixReplayOrSame)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)

theorem exact_OpenActualBottomMatrixCases : OpenActualBottomMatrixCases := by
  intro S K W A F Decl DA R TV HV fallback Qrow leaves origin s P V Va Ann U M Tg base baseM C Q front leaf old
    headers tagSeven rawEq B α Γ ctx targetCtx ty arg depth q payload r left right qQ held dstColumn leftQ rightQ
  have sourceAnn :=
    (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers B α Γ ctx ty q qQ).1
  have imageAnn :=
    (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers B α Γ targetCtx ty left leftQ).1
  have endpoints := endpointBundle s base Tg V TV baseM targetCtx ty left right leftQ rightQ
  rw [rawEq]
  exact exact_OpenBottomMatrixReplayOrSame S K C s F Decl TV HV Tg Tg A.contextGuard A.typeGuard A.scalar
    base base (chosenH A.probes W) Q A.least Qrow origin leaves tagSeven B α Γ arg depth targetCtx ty
    q payload r left right sourceAnn held dstColumn imageAnn endpoints

#print axioms exact_OpenActualBottomMatrixCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomActualMatrixCasesProofV1
