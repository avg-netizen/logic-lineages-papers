module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCode
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJCompleteProof

/-! The two accessibility fields of the constructor induction (L) for the
concrete bag and argument programs. The parsed typed list induction is
performed in the same installed presentation. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (membership)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms baseOf extrasOf)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn argumentsOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowApp)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

structure BagAccessRows (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop where
  baseAccessible : ∀ (α : Type) (Γ : List (Formula α)) (x m : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (baseOf Q x m) →
    D A.presentation c Γ (membership true m)
  extrasAccessible : ∀ (α : Type) (Γ : List (Formula α)) (x m : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (extrasOf Q x m) →
    D A.presentation c Γ (membership true m)

def ConstructorBagAccessRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms),
    A.probes.applicationGuard = windowApp A → JoinedAt A L₀ U c → CarrierTypingCases A c →
    P.argument = constructorArgument A.scalar A.least (K.map encodeTy) →
    Q.base = coordinateBag A.scalar A.least (K.map encodeTy) false →
    Q.extras = coordinateBag A.scalar A.least (K.map encodeTy) true →
    BagAccessRows A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1
