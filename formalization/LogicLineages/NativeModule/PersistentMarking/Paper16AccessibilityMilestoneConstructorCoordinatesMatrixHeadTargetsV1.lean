module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMatrixHeadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

def ConstructorMatrixOrdinaryImage : Prop :=
  ∀ (P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head base image : OTerm α) (goal : Formula α),
    D B Γ (graph3 (singletonMatrixValue P) (suc image) input depth (namedTerm 4 head base)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (bs : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (graph3 (matrixArgumentValue P) bs (input.relabel j) (depth.relabel j) (base.relabel j)) →
      D B Δ (eqn (image.relabel j) (namedTerm 4 (head.relabel j) bs)) →
      D B Δ (unary cellHead (numeral 4) (image.relabel j)) → D B Δ (goal.relabel j)) → D B Γ goal

def ConstructorMatrixNumberedImage : Prop :=
  ∀ (P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head ty label base extras image : OTerm α) (goal : Formula α),
    D B Γ (graph3 (singletonMatrixValue P) (suc image) input depth (numberedTerm head ty label base extras)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (bs es : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (graph3 (matrixArgumentValue P) bs (input.relabel j) (depth.relabel j) (base.relabel j)) →
      D B Δ (graph3 (matrixArgumentValue P) es (input.relabel j) (depth.relabel j) (extras.relabel j)) →
      D B Δ (eqn (image.relabel j) (numberedTerm (head.relabel j) (ty.relabel j) (label.relabel j) bs es)) →
      D B Δ (unary cellHead (numeral 5) (image.relabel j)) → D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMatrixHeadTargetsV1
