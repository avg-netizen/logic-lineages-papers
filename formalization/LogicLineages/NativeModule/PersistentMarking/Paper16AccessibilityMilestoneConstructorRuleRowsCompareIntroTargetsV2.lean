module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets

/-! Introduction of the concrete induction comparison from the checked
coordinate reports used by each original constructor rule. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)

def MultisetEarlierFromBound : Prop :=
  ∀ (d : Program 3) (coord : Program 1) (fuel : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x' x mb' mb bound witness : OTerm α),
    Nonempty (Derivation B Γ (unary coord mb' x')) →
    Nonempty (Derivation B Γ (unary coord mb x)) →
    Nonempty (Derivation B Γ (programGraph fuel bound ![x',x])) →
    Nonempty (Derivation B Γ (checkedCertificate d mb mb' witness)) →
    Nonempty (Derivation B Γ (ltF witness bound)) →
    Nonempty (Derivation B Γ (Accepted (multisetEarlier d coord fuel) x' x))

structure CompareIntro (d : Program 3) (Q : ConstructorPrograms) (bf ef : Program 2)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (x' x : OTerm α) : Prop where
  head : ∀ r' r : OTerm α,
    Nonempty (Derivation B Γ (unary Q.rank r' x')) →
    Nonempty (Derivation B Γ (unary Q.rank r x)) →
    Nonempty (Derivation B Γ (ltF r' r)) →
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) x' x))
  base : ∀ r : OTerm α,
    Nonempty (Derivation B Γ (unary Q.rank r x')) →
    Nonempty (Derivation B Γ (unary Q.rank r x)) →
    Nonempty (Derivation B Γ (Accepted (multisetEarlier d Q.base bf) x' x)) →
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) x' x))
  mark : ∀ r m : OTerm α,
    Nonempty (Derivation B Γ (unary Q.rank r x')) →
    Nonempty (Derivation B Γ (unary Q.rank r x)) →
    Nonempty (Derivation B Γ (unary Q.base m x')) →
    Nonempty (Derivation B Γ (unary Q.base m x)) →
    Nonempty (Derivation B Γ (atom numberedHeader x')) →
    Nonempty (Derivation B Γ (atom ordinaryHeader x)) →
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) x' x))
  lower : ∀ r m k' k : OTerm α,
    Nonempty (Derivation B Γ (unary Q.rank r x')) →
    Nonempty (Derivation B Γ (unary Q.rank r x)) →
    Nonempty (Derivation B Γ (unary Q.base m x')) →
    Nonempty (Derivation B Γ (unary Q.base m x)) →
    Nonempty (Derivation B Γ (atom numberedHeader x')) →
    Nonempty (Derivation B Γ (atom numberedHeader x)) →
    Nonempty (Derivation B Γ (unary finiteLabelValue k' x')) →
    Nonempty (Derivation B Γ (unary finiteLabelValue k x)) →
    Nonempty (Derivation B Γ (ltF k' k)) →
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) x' x))
  extras : ∀ r m : OTerm α,
    Nonempty (Derivation B Γ (unary Q.rank r x')) →
    Nonempty (Derivation B Γ (unary Q.rank r x)) →
    Nonempty (Derivation B Γ (unary Q.base m x')) →
    Nonempty (Derivation B Γ (unary Q.base m x)) →
    Nonempty (Derivation B Γ (Accepted labelSame x' x)) →
    Nonempty (Derivation B Γ (Accepted (multisetEarlier d Q.extras ef) x' x)) →
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) x' x))

def ConstructorComparisonIntro : Prop :=
  ∀ (d : Program 3) (Q : ConstructorPrograms) (bf ef : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x' x : OTerm α),
    CompareIntro d Q bf ef B Γ x' x

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
