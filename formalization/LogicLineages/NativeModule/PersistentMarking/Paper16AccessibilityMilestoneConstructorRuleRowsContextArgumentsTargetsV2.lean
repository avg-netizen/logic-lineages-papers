module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalEqualityTest (equalityTest)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues atEndpoint multisetEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (emptyScratchTest)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms argumentsOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def ArgumentBagStep (A : InstalledWindow S K W) (c : Nat) (slot : Program 3)
    (extra : Bool) (fuel : Program 2) {α : Type} (Γ : List (Formula α)) (y x : OTerm α) : Prop :=
  let scratch := scratchBag A.scalar slot (K.map encodeTy) extra
  let raw := coordinateBag A.scalar slot (K.map encodeTy) extra
  D A.presentation c Γ (Accepted (compareValues equalityTest scratch) y x) ∨
    D A.presentation c Γ (Accepted (atEndpoint (emptyScratchTest scratch) 0) y x) ∨
    D A.presentation c Γ (Accepted (multisetEarlier (dCore A.scalar A.path permutation) raw fuel) y x)

def ContextArgumentsComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (slot : Program 3) (fuel : Bool → Program 2),
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    CarrierTypingCases A c → CarrierDownward A c →
    ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (argumentsOn A P x) →
    (∀ extra, ArgumentBagStep A c slot extra (fuel extra) Γ y x) →
    D A.presentation c Γ (argumentsOn A P y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsTargetsV2
