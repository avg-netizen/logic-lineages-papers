module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (expectedLabelEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1 (fAbsArgumentsCheck)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms carrierOn typedOn argumentsOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def fAbsInstancePrior (Q : ConstructorPrograms) : Program 3 :=
  .composition (expectedLabelEarlier Q) ![.projection 0,.projection 1]

def fAbsInstanceHead : Program 3 := .composition constructorHead (fun _ => .projection 0)

/-- The actual β result, original constructor and supplied term share
one tape. The FAbs instance is earlier by its label; its new argument
is checked against the observed application argument. -/
def fAbsInstanceCheck (i : Program 1) (slot : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) : Program 3 :=
  conjunction (fAbsInstancePrior Q) (conjunction fAbsInstanceHead (fAbsArgumentsCheck i slot types))

def FAbsInstanceComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms) (slot : Program 3)
    (bf ef : Program 2) (σ τ : Ty),
    τ ∈ K → P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    ∀ (α : Type) (Γ : List (Formula α)) (x u y : OTerm α),
    D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (typedOn A σ u) → D A.presentation c Γ (computableOn A σ u) →
    D A.presentation c Γ (carrierOn A c y) → D A.presentation c Γ (typedOn A τ y) →
    D A.presentation c Γ (programGraph (fAbsInstanceCheck A.scalar slot (K.map encodeTy) Q) (suc z) ![y,x,u]) →
    D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceTargetsV1
