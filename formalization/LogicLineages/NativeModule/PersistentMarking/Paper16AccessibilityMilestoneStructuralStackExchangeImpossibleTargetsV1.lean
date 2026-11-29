module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1

/-! The original exchange has no nil argument edge or mismatched/rigid term edge. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImpossibleTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def OpenExchangeArgumentsRejectZero : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (first : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    D B Γ (eqn (if first then a else b) z) →
    G B Γ (exchangeProjection false H Dec Bag) (suc z) ![a,b] →
    D B Γ ⊥

def OpenExchangeTermsRejectShape : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (left right : Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (fs gs : List (OTerm α)),
    (left ≠ right ∨ left ∉ [2,4,5,6]) →
    G B Γ (exchangeProjection true H Dec Bag) (suc z) ![packedEndpoint left fs,packedEndpoint right gs] →
    D B Γ ⊥

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImpossibleTargetsV1
