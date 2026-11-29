module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1

structure MatrixInterchangeReports (term : Bool) (F G J L : Program 3) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α))
    (raw a b c e af bf cf ef depth li lo ri ro : OTerm α) : Prop where
  leftInner : D B Γ (matrixPass term F a af depth raw li)
  leftOuter : D B Γ (matrixPass term G b bf depth li lo)
  rightInner : D B Γ (matrixPass term J c cf depth raw ri)
  rightOuter : D B Γ (matrixPass term L e ef depth ri ro)

def OpenMatrixPassCases : Prop :=
  ∀ (term : Bool) (F : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (input base depth raw : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixPass term F (input.relabel j) (base.relabel j) (depth.relabel j) (raw.relabel j) out) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenMatrixInterchangeChild : Prop :=
  ∀ (term : Bool) (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw child a b c e af bf cf ef depth : OTerm α) (goal : Formula α),
    D B Γ (ltF child raw) →
    D B Γ (interchangeBelow F G J L raw) →
    D B Γ (interchangeBound F G J L a b c e af bf cf ef) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (li lo ri ro : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MatrixInterchangeReports term F G J L B Δ (child.relabel j)
        (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
        (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) (depth.relabel j) li lo ri ro →
      D B Δ (eqn lo ro) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def MatrixPassUnderBinder : Prop :=
  ∀ (term : Bool) (F : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (input base depth raw out : OTerm α),
    D B Γ (matrixPass term F input base (suc depth) raw out) ↔
    D B Γ (matrixColumnReport term F input (suc (OrdinaryArithmetic.addTerm base depth)) raw out)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1
