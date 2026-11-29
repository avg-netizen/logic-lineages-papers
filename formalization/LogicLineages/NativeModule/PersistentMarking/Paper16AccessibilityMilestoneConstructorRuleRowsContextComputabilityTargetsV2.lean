module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalAccessibilityRules (certificate)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms typedOn argumentsOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

def ContextChangedArgumentComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (slot : Program 3) (extra : Bool) (fuel : Program 2) (τ : Ty),
    let types := K.map encodeTy
    let raw := coordinateBag A.scalar slot types extra
    let scratch := scratchBag A.scalar slot types extra
    P.argument = constructorArgument A.scalar slot types → τ ∈ K →
    CarrierTypingCases A c → CarrierDownward A c →
    ∀ (α : Type) (Γ : List (Formula α)) (x y t key : OTerm α),
    D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (typedOn A τ key) →
    D A.presentation c Γ (unary scratch t y) →
    D A.presentation c Γ (memberGraph t key) →
    D A.presentation c Γ (Accepted (multisetEarlier (dCore A.scalar A.path permutation) raw fuel) y x) →
    D A.presentation c Γ (computableOn A τ key)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityTargetsV2
