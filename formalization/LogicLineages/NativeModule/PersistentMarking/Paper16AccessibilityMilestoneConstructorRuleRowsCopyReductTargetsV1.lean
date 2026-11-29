module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower emptyScratchTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def testCopyBag (i : Program 1) (G : Program 3) (types : List Nat) (Q : ConstructorPrograms) : Program 2 :=
  .composition (allCopyRelations (canonicalLower i G types Q))
    ![atEndpoint (scratchBag i G types false) 0,.projection 1]

def canonicalCopy (i : Program 1) (G : Program 3) (types : List Nat) (Q : ConstructorPrograms) : Program 2 :=
  conjunction (rankEarlier Q) (conjunction (atEndpoint constructorHead 0)
    (conjunction (atEndpoint (emptyScratchTest (scratchBag i G types true)) 0)
      (testCopyBag i G types Q)))

/-- For the actual target slot, the compiled copy gate returns the lower
self-copy relation with the original source. -/
def CheckedCopyMember : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y x a : OTerm α),
    Nonempty (Derivation B Γ (Accepted (canonicalCopy i G types Q) y x)) →
    Nonempty (Derivation B Γ (Accepted (constructorArgument i G types) y a)) →
    Nonempty (Derivation B Γ (Accepted (canonicalLower i G types Q) a x))

def CopyReductFromCanonicalGate : Prop :=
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
      D A.presentation c Γ (Accepted (canonicalCopy A.scalar slotLeast (K.map encodeTy) Q) y x) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1
