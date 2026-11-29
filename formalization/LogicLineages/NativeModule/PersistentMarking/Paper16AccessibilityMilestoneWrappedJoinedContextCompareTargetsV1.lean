module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2

/-! Introduce the original contextual comparison from the actual moving
coordinate descent and the original stationary coordinate reports. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier labelSame)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead numberedHeader finiteLabelValue)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2 (constructorContextCheck)

def OpenContextLabelSame : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x y label : OTerm α),
    D B Γ (unary numberedHeader (suc z) x) → D B Γ (unary numberedHeader (suc z) y) →
    D B Γ (unary finiteLabelValue label x) → D B Γ (unary finiteLabelValue label y) →
    D B Γ (Accepted labelSame y x)

def OpenContextComparison : Prop :=
  ∀ (d G : Program 3) (i : Program 1) (types : List Nat)
    (Q : ConstructorPrograms) (bf ef : Program 2) (extra : Bool),
    Q.base = coordinateBag i G types false →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x y rank fixedScratch : OTerm α),
    D B Γ (unary Q.rank rank x) → D B Γ (unary Q.rank rank y) →
    D B Γ (unary constructorHead (suc z) y) →
    D B Γ (unary (scratchBag i G types (!extra)) fixedScratch x) →
    D B Γ (unary (scratchBag i G types (!extra)) fixedScratch y) →
    (if extra then D B Γ (Accepted labelSame y x) else True) →
    D B Γ (Accepted (multisetEarlier d (if extra then Q.extras else Q.base) (if extra then ef else bf)) y x) →
    D B Γ (Accepted (constructorContextCheck d i G types Q bf ef) y x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareTargetsV1
