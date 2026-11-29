module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextMemoProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

/-- Positive original pair keys expose the actual preceding table with
the same passive input. The continuation is in the original calculus. -/
def MatrixPreviousTable : Prop :=
  ∀ (R : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw lower : OTerm α) (goal : Formula α),
    D B Γ (ltF lower (pairTerm depth raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior old : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc prior) (pairTerm (depth.relabel j) (raw.relabel j))) →
      D B Δ (contextualTable R old (input.relabel j) prior) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def MatrixAssembleRow : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw prior old term args : OTerm α),
    let R := singletonMatrixStage bound
    let tape : Fin 4 → OTerm α := ![prior,old,input,z]
    D B Γ (eqn (suc prior) (pairTerm depth raw)) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) term tape) →
    D B Γ (programGraph matrixArgs args tape) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons term args) ![input,depth,raw])

def MatrixRowsAtPositiveKey : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw lower : OTerm α) (goal : Formula α),
    D B Γ (ltF lower (pairTerm depth raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (term args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (selectedContextMemo (singletonMatrixStage bound)) (rawCons term args)
        ![input.relabel j,depth.relabel j,raw.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def MatrixLambdaInvert : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth bind body output : OTerm α) (goal : Formula α),
    D B Γ (programGraph (singletonMatrixValue bound) (suc output)
      ![input,depth,lambdaTerm bind body]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (transformed args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (selectedContextMemo (singletonMatrixStage bound)) (rawCons transformed args)
        ![input.relabel j,suc (depth.relabel j),body.relabel j]) →
      D B Δ (eqn (output.relabel j) (lambdaTerm (bind.relabel j) transformed)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesTargetsV1
