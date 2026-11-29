module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

/-- Assemble the term projection of the actual selected matrix row from
the open predecessor-stage report. The other column is evaluated in place. -/
def MatrixTermFromStage : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw result : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (ltF z (pairTerm depth raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior old : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc prior) (pairTerm (depth.relabel j) (raw.relabel j))) →
      D B Δ (contextualTable R old (input.relabel j) prior) →
      D B Δ (programGraph (matrixRoute (matrixTermCases bound)) (result.relabel j)
        ![prior,old,input.relabel j,z])) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc result) ![input,depth,raw])

/-- Assemble the argument projection of the same row. -/
def MatrixArgumentsFromStage : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw result : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (ltF z (pairTerm depth raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior old : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc prior) (pairTerm (depth.relabel j) (raw.relabel j))) →
      D B Δ (contextualTable R old (input.relabel j) prior) →
      D B Δ (programGraph matrixArgs (result.relabel j) ![prior,old,input.relabel j,z])) →
    D B Γ (programGraph (matrixArgumentValue bound) result ![input,depth,raw])

/-- The actual bound callback is selected at a literal tag-one node, then
read through the predecessor that produces the matrix term column. -/
def MatrixValueAtBound : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth ty index value : OTerm α),
    let raw := namedTerm 1 ty index
    D B Γ (programGraph bound (suc value) ![input,depth,raw]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc value) ![input,depth,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1
