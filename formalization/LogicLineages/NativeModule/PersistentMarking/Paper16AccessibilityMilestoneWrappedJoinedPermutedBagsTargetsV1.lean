module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedListTargets

/-! Original constructor coordinate reports obtained from a physical raw
slot permutation in the same parent context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (baseSlots extraSlots scratchBag coordinateBag)

def SharedConstructorBagsFromSlotPermutation : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y ctx slotsX slotsY listX listY : OTerm α) (goal : Formula α),
    let read := if extras then extraSlots else baseSlots
    D B Γ (unary rawContext ctx x) → D B Γ (unary rawContext ctx y) →
    D B Γ (unary read slotsX x) → D B Γ (unary read slotsY y) →
    D B Γ (unary parsedPayload listX slotsX) → D B Γ (unary parsedPayload listY slotsY) →
    D B Γ (programGraph permutation (suc z) ![listX,listY]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch bag : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (scratchBag i G types extras) scratch (x.relabel j)) →
      D B Δ (unary (scratchBag i G types extras) scratch (y.relabel j)) →
      D B Δ (unary (coordinateBag i G types extras) bag (x.relabel j)) →
      D B Δ (unary (coordinateBag i G types extras) bag (y.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsTargetsV1
