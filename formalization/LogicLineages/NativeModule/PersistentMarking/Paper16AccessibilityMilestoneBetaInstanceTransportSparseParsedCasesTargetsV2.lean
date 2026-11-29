module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)

/-- The original successful parser reads a real raw nil or a literal
nonempty sparse cell and its physical original scratch cons. -/
def SparseParsedCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw decoded : OTerm α) (goal : Formula α),
    D B Γ (parserGraph (suc decoded) raw) →
    (∀ (Δ : List (Formula α)), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (eqn raw z) → D B Δ (eqn decoded z) → D B Δ goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head tail scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (raw.relabel j) (rawCons head tail)) →
      D B Δ (ltF tail (raw.relabel j)) →
      D B Δ (parserGraph (suc scratch) tail) →
      D B Δ (consGraph (decoded.relabel j) head scratch) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV2
