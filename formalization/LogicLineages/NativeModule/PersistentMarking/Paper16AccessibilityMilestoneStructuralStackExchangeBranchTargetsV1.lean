module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Interpret the literal guards and alternatives of an exchange at a known tagged raw source. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

def ExchangeConjunctionReject : Prop :=
  ∀ (n : Nat) (p q : Program n) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin n → OTerm α),
    D B Γ (programGraph (conjunction p q) (suc z) xs).not →
    G B Γ (conjunction p q) z xs

def ExchangeConjunctiveEither : Prop :=
  ∀ (p q r : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 4 → OTerm α),
    (G B Γ (exchangeEither (conjunction p q) r) (suc z) xs ↔
      D B Γ (programGraph (conjunction p q) (suc z) xs ⊔ programGraph r (suc z) xs))

def PackedFieldsParserCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fields : List (OTerm α)) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc scratch) (packedBody (fields.map (fun x => x.relabel j)))) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def ExchangeTagReport : Prop :=
  ∀ (want actual : Nat) (p : Program 4) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (xs : Fin 4 → OTerm α) (body scratch : OTerm α),
    G B Γ p (rawCons (numeral actual) body) xs →
    D B Γ (parserGraph (suc scratch) body) →
    G B Γ (tagAt want p) (if actual = want then suc z else z) xs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1
