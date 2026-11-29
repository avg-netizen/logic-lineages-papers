module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets

/-! Append at the physical Stat partition commutes with the original
canonical address mapper. Dropped zero addresses are handled in the
same context, using the very same selected child computation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (prependSlot addressSlots)

def PrependSlotCommutesAppend : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx seed tail suffix joined prepTail prepJoined : OTerm α),
    D B Γ (appendGraph joined tail suffix) →
    D B Γ (programGraph (prependSlot L types) prepTail ![seed,tail,ctx]) →
    D B Γ (programGraph (prependSlot L types) prepJoined ![seed,joined,ctx]) →
    D B Γ (appendGraph prepJoined prepTail suffix)

def addressAppendClause {α : Type} (L : Program 3) (types : List Nat)
    (left right ctx mappedRight joined mappedLeft mappedJoined : OTerm α) : Formula α :=
  (appendGraph joined left right ⊓
    (graph2 (addressSlots L types) mappedLeft left ctx ⊓
      graph2 (addressSlots L types) mappedJoined joined ctx)).imp
      (appendGraph mappedJoined mappedLeft mappedRight)

def addressAppendMatrix {α : Type} (L : Program 3) (types : List Nat)
    (left right ctx mappedRight : OTerm α) : Formula (α ⊕ Fin 3) :=
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  addressAppendClause L types (left.relabel Sum.inl) (right.relabel Sum.inl)
    (ctx.relabel Sum.inl) (mappedRight.relabel Sum.inl) (v 0) (v 1) (v 2)

def addressAppendAt {α : Type} (L : Program 3) (types : List Nat)
    (left right ctx mappedRight : OTerm α) : Formula α :=
  allBlock (addressAppendMatrix L types left right ctx mappedRight)

def addressAppendMotive {α : Type} (L : Program 3) (types : List Nat)
    (right ctx mappedRight : OTerm α) : Formula (α ⊕ Fin 1) :=
  addressAppendAt L types (.var (.inr 0)) (right.relabel Sum.inl) (ctx.relabel Sum.inl) (mappedRight.relabel Sum.inl)

def AddressSlotsCommuteAppend : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right ctx joined mappedLeft mappedRight mappedJoined : OTerm α),
    D B Γ (appendGraph joined left right) →
    D B Γ (graph2 (addressSlots L types) mappedLeft left ctx) →
    D B Γ (graph2 (addressSlots L types) mappedRight right ctx) →
    D B Γ (graph2 (addressSlots L types) mappedJoined joined ctx) →
    D B Γ (appendGraph mappedJoined mappedLeft mappedRight)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1
