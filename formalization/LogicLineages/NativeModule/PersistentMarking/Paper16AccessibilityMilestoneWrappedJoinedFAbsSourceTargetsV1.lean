module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2

/-! The actual abstraction creation source and target tapes in the installed body. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1 (FAbsPhysicalImage)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenFAbsRootWitness : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let payload : OTerm α := rawCons (numeral 5) (packedBody [])
    D B Γ (programGraph (rawRootAt 5 0) (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload))

def OpenWrappedFAbsSource : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (C : Program 3) (s : Settings) (Va Ann : Program 1) (H : Program 2)
    (leaves : Nat → Program 3) (rawBase base : Program 2) (rawT V T : Program 1)
    (window : Program 3) (Qr : ConstructorPrograms),
    let front := fAbsClosedFrontLeaf Va (labelFrontLeaf leaves)
    let leaf := withBetaLeaf Va (matrixBetaAt Va H) (headFrontLeaf front)
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar window A.least
      (chosenH A.probes W) Qr old →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q w r : OTerm α) (goal : Formula α),
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (programGraph (rawRootAt 5 0) (suc z) ![ctx,ty,q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (f dom cod label bs es liftedBs liftedEs fullEs oldParse parsed joined singleton : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      FAbsPhysicalImage B Δ f dom cod label bs es liftedBs liftedEs fullEs oldParse parsed joined singleton
        (q.relabel j) (r.relabel j) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSourceTargetsV1
