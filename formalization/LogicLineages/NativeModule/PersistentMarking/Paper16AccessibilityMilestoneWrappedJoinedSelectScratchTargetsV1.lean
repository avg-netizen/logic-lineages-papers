module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMemberTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedScratchAllMembersTargets

/-! A physical selected child survives the original sorted scalar bag.
The optional address scan's positive outputs carry their actual scalars,
which makes the original checkedScratch branch retain the exact bag. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (childAddress addressSlots baseSlots extraSlots scratchBag)

def PositiveSlotScalars (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (i : Program 1) (G : Program 3) (types : List Nat) (ctx : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (seed value : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) →
    D B Δ (programGraph (childAddress G types) (suc value) ![ctx.relabel j,seed]) →
    D B Δ (unary i (suc z) (suc value))

def OpenTypedMappedScratch : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx raw mapped bag : OTerm α),
    PositiveSlotScalars B Γ i G types ctx →
    D B Γ (programGraph (addressSlots G types) mapped ![raw,ctx]) →
    D B Γ (unary sort bag mapped) →
    D B Γ (unary (typedScratch i) (suc z) bag)

def OpenSelectCandidateScratchMember : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x ctx slot raw seed value : OTerm α) (goal : Formula α),
    let reader := if extras then extraSlots else baseSlots
    PositiveSlotScalars B Γ i G types ctx →
    D B Γ (unary rawContext ctx x) →
    D B Γ (unary reader slot x) →
    D B Γ (unary parsedPayload raw slot) →
    D B Γ (memberGraph raw seed) →
    D B Γ (programGraph (childAddress G types) (suc value) ![ctx,seed]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (bag : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (scratchBag i G types extras) bag (x.relabel j)) →
      D B Δ (memberGraph bag (suc (value.relabel j))) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1
