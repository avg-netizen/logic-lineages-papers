module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

/-! Each column evaluates the original algorithm on the genuine strictly earlier rows. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeColumnStepTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursion (lookup)
open NumberedWindowExchangeAlgorithm (table termNext argsNext)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowPairAlgorithm (decode)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

def ExchangeEarlier (hp : HeadPairs) (prior old : Nat) : Prop :=
  ∀ child, child < prior+1 →
    evaluate lookup ((prior-child) ::ᵥ old ::ᵥ nil) = exchangeCode hp child

def ExchangeTermStepFit : Prop :=
  ∀ (hp : HeadPairs) (H : Program 2) (D : Program 1) (B : Program 2),
    ExchangeHeadFit hp H → DeclarationTypeFit D → ExchangeBagFit B →
    ∀ (prior old a b : Nat), decode (prior+1) = some (a,b) → ExchangeEarlier hp prior old →
      evaluate (exchangeTermStage H D B) (prior ::ᵥ old ::ᵥ 0 ::ᵥ 0 ::ᵥ nil) =
        (termNext hp (table hp (prior+1)) a b).toNat

def ExchangeArgsStepFit : Prop :=
  ∀ (hp : HeadPairs) (prior old a b : Nat), decode (prior+1) = some (a,b) →
    ExchangeEarlier hp prior old →
    evaluate exchangeArgsStage (prior ::ᵥ old ::ᵥ 0 ::ᵥ 0 ::ᵥ nil) =
      (argsNext (table hp (prior+1)) a b).toNat

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeColumnStepTargetsV1
