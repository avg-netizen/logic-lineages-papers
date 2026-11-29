module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBetaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualImageProofV1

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
open Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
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

open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (lambdaHeader functionLambdaHeader)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (termReports onTape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramRawIntroProofV1 (exact_BetaRawRootIntro)
open Paper16AccessibilityMilestoneBetaTargetProgramLeafProofV1 (exact_CanonicalBetaLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneWrappedJoinedBetaProofV1 (exact_ConstructorBetaIntro)
open SourceComputabilityFormulaSupportProof (numeral)

private theorem betaShape (dom cod inner body result : OTerm α) :
    D B Γ (bit sourceIsAux ![auxiliaryTerm dom cod (lambdaTerm dom body) inner,betaPayload,result]) ∧
    D B Γ (bit functionLambdaHeader ![auxiliaryTerm dom cod (lambdaTerm dom body) inner,betaPayload,result]) := by
  let fn := lambdaTerm dom body
  let xs : Fin 3 → OTerm α := ![auxiliaryTerm dom cod fn inner,betaPayload,result]
  obtain ⟨cell⟩ := canonicalCell (body:=B) (Γ:=Γ) (numeral 2 : OTerm α) (packedBody [dom,body])
  let test : Program 1 := .composition equalityTest ![cellHead,literal 1 2]
  have matched : D B Γ (unary test (suc z) fn) := by
    apply compositionValue equalityTest ![cellHead,literal 1 2] (suc z) ![fn] ![numeral 2,numeral 2]
      (equalitySelf (numeral 2))
    intro i
    exact Fin.cases (⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ :
      D B Γ (unary cellHead (numeral 2) fn))
      (Fin.cases (literalGraph 2 ![fn]) (fun n => Fin.elim0 n)) i
  have head : D B Γ (unary lambdaHeader (suc z) fn) :=
    conjunctionAccept cellGood test ![fn] ⟨Derivation.conjunctionLeft cell⟩ matched
  obtain ⟨aux,fields⟩ := termReports (body:=B) (Γ:=Γ) dom cod fn inner
  refine ⟨onTape termShape 0 (suc z) xs aux,?_⟩
  apply compositionValue lambdaHeader ![frameSlot 2 0] (suc z) xs ![fn] head
  intro i
  obtain rfl := Fin.eq_zero i
  exact onTape (field 2) 0 fn xs fields.2.2.1

set_option maxHeartbeats 300000 in
theorem exact_OpenActualBetaTypedImage : OpenActualBetaTypedImage := by
  intro S K W A F Decl DA R TV HV fallback Qrow leaves s P V Va Ann U Tg base baseM C Q front leaf old
    decl headers rawEq B α Γ ctx ty dom cod inner body r q positive qQ rQ
  let fn := lambdaTerm dom body
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  have windows := endpointBundle s base Tg V TV baseM ctx ty q r qQ rQ
  have shape := betaShape (B:=B) (Γ:=Γ) dom cod inner body r
  have seen : D B Γ (bit (leaf 6) ![q,betaPayload,r]) :=
    exact_CanonicalBetaLeaf Va U (headFrontLeaf front) B α Γ dom cod fn inner body r
      windows.sourceSyntax windows.targetSyntax ⟨refl _⟩ positive
  have original : D B Γ (programGraph old (suc z) ![ctx,ty,q,rootWitnessTerm betaPayload,r]) := by
    simpa only [old,typedStrictDualRaw,other] using
      exact_BetaRawRootIntro C s base base leaf other Tg Va Tg B α Γ ctx ty q r
        shape.1 seen shape.2 windows.sourceSyntax windows.targetSyntax windows.sourceCovered windows.targetCovered
        windows.sourceStrict windows.targetStrict
  rw [rawEq]
  exact exact_ConstructorBetaIntro S K C A.contextGuard A.typeGuard A.scalar Q A.least
    (chosenH A.probes W) Qrow old B α Γ ctx ty q r original

#print axioms exact_OpenActualBetaTypedImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualImageProofV1
