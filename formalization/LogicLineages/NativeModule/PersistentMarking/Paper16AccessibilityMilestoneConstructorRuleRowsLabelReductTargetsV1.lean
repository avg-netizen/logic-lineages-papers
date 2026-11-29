module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1

/-! Mark and lower reduct computability using the executed canonical gate
and the precise smaller-constructor hypothesis of the manuscript induction. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareConstructors)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalMark canonicalLower)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def LabelReductFromCanonicalGate : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    (slotLeast : Program 3) (bf ef : Program 2) (τ : Ty),
    τ ∈ K →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slotLeast (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    ∀ (α : Type) (Γ : List (Formula α)) (y x : OTerm α),
      D A.presentation c Γ (carrierOn A c y) →
      D A.presentation c Γ (typedOn A τ y) →
      D A.presentation c Γ (argumentsOn A P x) →
      D A.presentation c Γ (smallerOn A c P Q x) →
      (D A.presentation c Γ (Accepted (canonicalMark A.scalar slotLeast (K.map encodeTy) Q) y x) ∨
        D A.presentation c Γ (Accepted (canonicalLower A.scalar slotLeast (K.map encodeTy) Q) y x)) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1
