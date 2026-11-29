module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesTargetsV1

/-! Open the actual FAbs matrix coordinate and ordered parse witnesses in
the original relative formula scope. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1

def FAbsMappedPhysicalUse (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (f dom cod label singleton left right : OTerm α) (goal : Formula α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
    (nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs oldImage parsedImage joinedImage : OTerm β),
    (∀ p ∈ Γ, p.relabel j ∈ Δ) →
    FAbsPhysicalImage B Δ (f.relabel j) (dom.relabel j) (cod.relabel j) (label.relabel j)
      nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs oldImage parsedImage joinedImage
      (singleton.relabel j) (left.relabel j) (right.relabel j) →
    D B Δ (goal.relabel j)

def OpenFAbsMatrixPhysicalFinish : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton
      q r left right nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs : OTerm α) (goal : Formula α),
    let H := lexicalInstanceShift F Decl TV HV
    let M := boundInstance H
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    FAbsPhysicalImage B Γ f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton q r →
    D B Γ (matrixColumnReport true M arg depth q left) →
    D B Γ (matrixColumnReport true M arg depth r right) →
    FAbsImageColumns M B Γ arg depth bs es liftedBs liftedEs fullEs nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs →
    FAbsMappedPhysicalUse B Γ f dom cod label singleton left right goal →
    D B Γ goal

def OpenFAbsMatrixPhysicalReplay : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton
      q r left right : OTerm α) (goal : Formula α),
    let H := lexicalInstanceShift F Decl TV HV
    let M := boundInstance H
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    FAbsPhysicalImage B Γ f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton q r →
    D B Γ (matrixColumnReport true M arg depth q left) →
    D B Γ (matrixColumnReport true M arg depth r right) →
    FAbsMappedPhysicalUse B Γ f dom cod label singleton left right goal →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1
