module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1

/-! The scope composition is generic in the three unchanged physical programs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def TypedBetaImageExistsAt (Q : Program 3) (U : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod arg body : OTerm α) (goal : Formula α),
    D B Γ (windowAt Q ctx dom arg) →
    D B Γ (windowAt Q (rawCons dom ctx) cod body) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ U (suc image) ![arg.relabel j,body.relabel j] →
      D B Δ (windowAt Q (ctx.relabel j) (cod.relabel j) image) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def TypedBetaImageMatrixAt (U : Program 2) (M : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg body image : OTerm α),
    G B Γ U (suc image) ![arg,body] →
    D B Γ (matrixColumnReport true M arg z body image)

def OpenTypedBetaColumnPair : Prop :=
  ∀ (Q : Program 3) (U : Program 2) (M : Program 3),
    TypedBetaImageExistsAt Q U → TypedBetaImageMatrixAt U M →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod arg a b : OTerm α) (goal : Formula α),
      D B Γ (windowAt Q ctx dom arg) →
      D B Γ (windowAt Q (rawCons dom ctx) cod a) →
      D B Γ (windowAt Q (rawCons dom ctx) cod b) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (left right : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        D B Δ (windowAt Q (ctx.relabel j) (cod.relabel j) left) →
        D B Δ (windowAt Q (ctx.relabel j) (cod.relabel j) right) →
        G B Δ U (suc left) ![arg.relabel j,a.relabel j] →
        G B Δ U (suc right) ![arg.relabel j,b.relabel j] →
        D B Δ (matrixColumnReport true M (arg.relabel j) z (a.relabel j) left) →
        D B Δ (matrixColumnReport true M (arg.relabel j) z (b.relabel j) right) →
        D B Δ (goal.relabel j)) →
      D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairTargetsV1
