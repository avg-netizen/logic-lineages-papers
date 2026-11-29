module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2

/-! Actual matrix argument values have positive physical image parsers
at every positive source parser. No parser completeness premise. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def OpenMatrixArgumentParser : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw input depth decoded mapped : OTerm α) (goal : Formula α),
    D B Γ (parserGraph (suc decoded) raw) →
    D B Γ (programGraph (matrixArgumentValue bound) mapped ![input,depth,raw]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc scratch) (mapped.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserTargetsV1
