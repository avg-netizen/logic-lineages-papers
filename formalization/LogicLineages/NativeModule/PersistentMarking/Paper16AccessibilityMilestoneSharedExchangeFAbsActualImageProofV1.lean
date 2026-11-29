module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsBodySyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsTypedRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualImageProofV1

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
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtIntroOtherRoot)
open Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsBodySyntaxProofV1 (exact_OpenActualFAbsBodySyntax)
open Paper16AccessibilityMilestoneSharedExchangeFAbsTypedRootProofV1 (exact_OpenFAbsTypedRootIntro)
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

set_option maxHeartbeats 280000 in
theorem exact_OpenActualFAbsTypedImage : OpenActualFAbsTypedImage := by
  intro S K W A F Decl DA R TV HV fallback Qrow leaves origin
    s P V Va Ann U Tg base baseM C Q front leaf old
    decl headers tagFive rawEq B α Γ ctx ty f dom cod label bs es liftedBs liftedEs fullEs oldParse parsed joined singleton
    q r payload frame qQ rQ
  let child := labelOutput f cod label liftedBs fullEs
  have body : D B Γ (unary Va (suc z) child) :=
    exact_OpenActualFAbsBodySyntax S K F Decl DA R TV HV fallback decl headers B α Γ ctx ty dom child rQ
  have windows := endpointBundle s base Tg V TV baseM ctx ty q r qQ rQ
  have replay : D B Γ (programGraph old (suc z) ![ctx,ty,q,rootWitnessTerm payload,r]) ∧
      D B Γ (programGraph (frameSlot 0 1) payload ![q,rootWitnessTerm payload,r]) :=
    exact_OpenFAbsTypedRootIntro C s Ann Va Tg Tg U base base leaves origin tagFive B α Γ
      ctx ty f dom cod label bs es liftedBs liftedEs fullEs oldParse parsed joined singleton frame body windows
  rw [rawEq]
  exact exact_ExtIntroOtherRoot S K C A.contextGuard A.typeGuard A.scalar Q A.least
    (chosenH A.probes W) Qrow old B α Γ ctx ty q (rootWitnessTerm payload) r 5 payload []
    (by decide) replay.1 replay.2 ⟨refl _⟩

#print axioms exact_OpenActualFAbsTypedImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualImageProofV1
