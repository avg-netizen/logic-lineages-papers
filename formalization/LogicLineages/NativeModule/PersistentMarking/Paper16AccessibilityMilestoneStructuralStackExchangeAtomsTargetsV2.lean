module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

/-! The original static head-pair and sparse bag comparisons used by the exchange table. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

def LiteralExchangeHeadFit : Prop := ∀ hp : HeadPairs, ExchangeHeadFit hp (literalHeadExchange hp)

def LiteralExchangeBagFit : Prop := ExchangeBagFit rawExchangeBag

def RawExchangeBagReports : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b da db : OTerm α),
    Nonempty (Derivation B Γ (parserGraph (suc da) a)) →
    Nonempty (Derivation B Γ (parserGraph (suc db) b)) →
    (G B Γ rawExchangeBag (suc z) ![a,b] ↔ G B Γ permutation (suc z) ![da,db])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsTargetsV2
