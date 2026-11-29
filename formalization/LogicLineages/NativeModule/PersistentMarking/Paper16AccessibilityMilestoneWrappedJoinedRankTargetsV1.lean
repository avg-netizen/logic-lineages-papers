module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

/-! The same head association used by the actual structural exchange
preserves the original constructor rank dispatch. The inputs are arbitrary
open heads and addresses, with the actual head extraction graphs provided. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode headRank)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (literalHeadExchange)

def OpenLexicalHeadPairCases : Prop :=
  ∀ (pairs : HeadPairs) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y : OTerm α) (goal : Formula α),
    D B Γ (programGraph (literalHeadExchange pairs) (suc z) ![x,y]) →
    (∀ a b, (a,b) ∈ pairs → ∀ Δ : List (Formula α),
      (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (eqn x (numeral a)) → D B Δ (eqn y (numeral b)) →
      D B Δ goal) → D B Γ goal

def OpenConstructorRanksAtExchangedHeads : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (x y f g : OTerm α) (goal : Formula α),
    D B Γ (unary headCode f x) → D B Γ (unary headCode g y) →
    D B Γ (programGraph (literalHeadExchange (fixed S K).equivalentHeads) (suc z) ![f,g]) →
    (∀ (Δ : List (Formula α)) (rank : OTerm α), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (unary (headRank S K) rank x) →
      D B Δ (unary (headRank S K) rank y) →
      D B Δ goal) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankTargetsV1
