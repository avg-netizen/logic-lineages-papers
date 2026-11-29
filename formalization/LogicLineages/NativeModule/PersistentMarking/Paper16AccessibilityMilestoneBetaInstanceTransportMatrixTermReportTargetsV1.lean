module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

/-- The term graph produces an actual successor report at every raw
source and gives the underlying row and head read. The initial zero row
is admitted as that actual row. -/
def MatrixTermReportCases : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (row term : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (selectedContextMemo (singletonMatrixStage bound)) row
        ![input.relabel j,depth.relabel j,raw.relabel j]) →
      D B Δ (unary cellHead term row) →
      D B Δ (programGraph (singletonMatrixValue bound) (suc term)
        ![input.relabel j,depth.relabel j,raw.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportTargetsV1
