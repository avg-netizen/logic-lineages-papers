module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyMembersTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowCopyAlgorithm

/-! The physical Copy guard reads only raw node fields. It is a redundant
check on successful original copyRows and a source of actual owner reports. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowCopyAlgorithm (Entries copy)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted atEndpoint)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneWrappedJoinedCopyMembersTargetsV2 (PhysicalCopyMembers)

/-- Inputs are the physical child and the original numbered owner. -/
def ownerFieldEqual (slot : Nat) : Program 2 :=
  .composition equalityTest ![atEndpoint (field slot) 0,atEndpoint (field slot) 1]

def ownerLabelStep : Program 2 :=
  .composition equalityTest ![atEndpoint (applyUnary .succ (field 2)) 0,atEndpoint (field 2) 1]

def physicalOwnerCheck : Program 2 :=
  conjunction (atEndpoint (header 5 5) 0) (conjunction (ownerFieldEqual 0)
    (conjunction (ownerFieldEqual 3) (conjunction (ownerFieldEqual 4) ownerLabelStep)))

def physicalCopyLabel : Program 3 := .composition ltTest ![constantZero 3,frameSlot 2 0]

def physicalCopyBag : Program 3 :=
  .composition (allCopyRelations physicalOwnerCheck)
    ![.composition parsedPayload ![frameSlot 1 2],.projection 0]

def physicalCopyCheck : Program 3 :=
  conjunction (onRaw (header 5 5) 0) (conjunction (onRaw (header 4 2) 2)
    (conjunction physicalCopyLabel physicalCopyBag))

def OpenPhysicalOwnerList : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q rawArgs f ann label bs es decoded : OTerm α),
    D B Γ (eqn q (labelOutput f ann (suc label) bs es)) →
    D B Γ (unary parsedPayload decoded rawArgs) →
    D B Γ (Accepted (allCopyRelations physicalOwnerCheck) decoded q) →
    PhysicalCopyMembers B Γ rawArgs f label bs es

def OpenPhysicalCopyCheck : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r : OTerm α) (goal : Formula α),
    D B Γ (programGraph physicalCopyCheck (suc z) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (f ann label bs es g rawArgs : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput f ann (suc label) bs es)) →
      D B Δ (eqn (r.relabel j) (markInput g rawArgs)) →
      PhysicalCopyMembers B Δ rawArgs f label bs es →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def CopyPhysicalCheckNumeric : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (q cert r : Nat),
    copy entries heads q r = true →
    evaluate physicalCopyCheck (q ::ᵥ cert ::ᵥ r ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1
