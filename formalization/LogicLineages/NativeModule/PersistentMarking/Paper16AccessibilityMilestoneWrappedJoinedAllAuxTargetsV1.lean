module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInversionTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualAddressedAllAuxProof

/-! The original beta, bottom and function-child clauses of one actual
wrapped application hop. Both the erased and the wrapped physical reports
stay available in the wrapped source body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAllAuxTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport equalEqn)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary rawCons)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof (reportCases)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalAtomicRefinementObjectTargets (packedBottomTerm)
open NumberedWindowInternalAtomicRefinementObjectChecks (exact_OpenAtomicRecognition)
open NumberedWindowInternalLiteralAtomicAddressReportProof (alignSource rebuildAddress renameAddress)
open NumberedWindowInternalLiteralAuxRootLeafFieldsProof (rawBottom)
open NumberedWindowInternalLiteralFunctionGuardInversionProof (Parts)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralCoveredMemoAuxRowProof (childAtWindow)
open NumberedWindowInternalSparsePackedDomainTargets (hasLeast)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralAddressedChildReportsProof (S hop)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (D)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAuxProfileNeutralSourceProof (lambdaAt)
open NumberedWindowInternalLiteralStrictDualCertifiedAllAuxProof (exact_OpenStrictDualCertifiedAllAux)
open NumberedWindowInternalLiteralDirectPhysicalReportProof (exact_OpenDirectPhysicalReportCases)
open NumberedWindowInternalNeutralFactsTargets (direct atom)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralAuxRootLeaf (functionLambdaHeader)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1 (RawFunctionExtension)


def OpenWrappedAddressedAllAux : Prop :=
  ∀     (C : Program 3) (X : Program 2) (s : Settings)
    (leaf : Nat → Program 3) (other : Program 3) (rawBase base : Program 2) (rawT V T i cv tv : Program 1)
    (L₀ : Program 3) (wrapped : Program 5) (c : Nat)
    (α : Type) (Γ : List (Formula α)) (t y ctx dom cod fn arg k : OTerm α)
    (goal : Formula α),
    let W := coveredMemoWindow C s rawBase rawT V
    let Z := strictSealedWindow C s base T
    let raw := strictDualRaw C s leaf other rawBase base rawT V T
    let L := guardedLeast (headerLeast (fullAuxiliaryDecorator L₀))
    let R₀ := rawWithTarget i cv tv (guardedRaw raw) L
    let R := rawWithTarget i cv tv wrapped L
    let data := S i cv tv R L
    let B := sourceBody data c
    RawFunctionExtension (guardedRaw raw) wrapped →
    D B Γ (eqn t (addressTerm ctx cod k)) →
    D B Γ (programGraph L (suc k) ![ctx,cod,auxiliaryTerm dom cod fn arg]) →
    D B Γ (direct data (hop cv tv R L) c t y) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (sc st before after cert q w r payload : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (addressReport (y.relabel j) sc st after) →
      D B Δ (eqn sc (ctx.relabel j)) → D B Δ (eqn st (cod.relabel j)) →
      D B Δ (eqn before (k.relabel j)) →
      D B Δ (programGraph L (suc before) ![sc,st,auxiliaryTerm (dom.relabel j) (cod.relabel j)
        (fn.relabel j) (arg.relabel j)]) →
      D B Δ (eqn w (rootWitnessTerm payload)) →
      D B Δ (bit (leaf 6) ![q,payload,r]) →
      D B Δ (bit functionLambdaHeader ![q,payload,r]) →
      D B Δ (hopCalls R₀ L sc st before cert after q w r) →
      D B Δ (hopCalls R L sc st before cert after q w r) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (sc st before after cert q w r d e f a child d' e' g a' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (addressReport (y.relabel j) sc st after) →
      D B Δ (eqn sc (ctx.relabel j)) → D B Δ (eqn st (cod.relabel j)) →
      D B Δ (eqn before (k.relabel j)) →
      D B Δ (programGraph L (suc before) ![sc,st,auxiliaryTerm (dom.relabel j) (cod.relabel j)
        (fn.relabel j) (arg.relabel j)]) →
      Parts B Δ q w r d e f a child d' e' g a' →
      D B Δ (programGraph (guardedRaw raw) (suc z) ![sc,rawCons d e,f,child,g] ⊓
        (childAtWindow W V sc d a ⊓ (hasLeast C X W s sc (rawCons d e) f ⊓
          (hasLeast C X W s sc (rawCons d e) g ⊓ hasLeast C X W s sc d a)))) →
      D B Δ (windowAt Z sc (rawCons d e) f ⊓ (windowAt Z sc (rawCons d e) g ⊓ windowAt Z sc d a)) →
      D B Δ (hopCalls R₀ L sc st before cert after q w r) →
      D B Δ (hopCalls R L sc st before cert after q w r) →
      D B Δ (goal.relabel j)) →
    D B Γ (atom bottomSource y ⊔ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAllAuxTargetsV1
