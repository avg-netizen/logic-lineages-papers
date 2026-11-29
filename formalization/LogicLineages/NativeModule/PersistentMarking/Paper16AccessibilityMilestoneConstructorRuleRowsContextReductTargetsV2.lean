module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (emptyScratchTest)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms carrierOn typedOn argumentsOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

def baseStep (d : Program 3) (Q : ConstructorPrograms) (bf : Program 2) : Program 2 :=
  conjunction (rankSame Q) (multisetEarlier d Q.base bf)

def extrasStep (d : Program 3) (Q : ConstructorPrograms) (ef : Program 2) : Program 2 :=
  conjunction (rankSame Q)
    (conjunction (baseSame Q) (conjunction labelSame (multisetEarlier d Q.extras ef)))

def scratchSame (i : Program 1) (slot : Program 3) (types : List Nat) (extra : Bool) : Program 2 :=
  compareValues equalityTest (scratchBag i slot types extra)

def scratchEmpty (i : Program 1) (slot : Program 3) (types : List Nat) (extra : Bool) : Program 2 :=
  atEndpoint (emptyScratchTest (scratchBag i slot types extra)) 0

def canonicalBaseStep (d : Program 3) (i : Program 1) (slot : Program 3)
    (types : List Nat) (Q : ConstructorPrograms) (bf : Program 2) : Program 2 :=
  conjunction (baseStep d Q bf)
    (conjunction (atEndpoint constructorHead 0)
      (either (scratchSame i slot types true) (scratchEmpty i slot types true)))

def canonicalExtrasStep (d : Program 3) (i : Program 1) (slot : Program 3)
    (types : List Nat) (Q : ConstructorPrograms) (ef : Program 2) : Program 2 :=
  conjunction (extrasStep d Q ef)
    (conjunction (atEndpoint constructorHead 0) (scratchSame i slot types false))

def constructorContextCheck (d : Program 3) (i : Program 1) (slot : Program 3)
    (types : List Nat) (Q : ConstructorPrograms) (bf ef : Program 2) : Program 2 :=
  either (canonicalBaseStep d i slot types Q bf) (canonicalExtrasStep d i slot types Q ef)

def ContextReductComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms) (slot : Program 3) (bf ef : Program 2) (τ : Ty),
    τ ∈ K → CarrierTypingCases A c → CarrierDownward A c →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.base = coordinateBag A.scalar slot (K.map encodeTy) false →
    Q.extras = coordinateBag A.scalar slot (K.map encodeTy) true →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c y) → D A.presentation c Γ (typedOn A τ y) →
    D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (Accepted (constructorContextCheck (dCore A.scalar A.path permutation)
      A.scalar slot (K.map encodeTy) Q bf ef) y x) →
    D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
