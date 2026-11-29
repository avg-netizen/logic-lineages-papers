module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedListTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortDefinitions

/-! The base and extra argument coordinates on the original least address.
The input list is decoded using the selected sparse list parser. An argument
slot is interpreted via the installed least program on the original parent
context and finite type window. The result is a sorted bag of child addresses,
repacked in the same sparse code used by the installed multiset presentation. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal afterPredecessor)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawLeast)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (numberedHeader)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms baseOf extrasOf)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def baseSlots : Program 1 :=
  branch numberedHeader (applyUnary (field 1) rawLeast) (applyUnary (field 3) rawLeast)

def extraSlots : Program 1 :=
  branch numberedHeader (constantZero 1) (applyUnary (field 4) rawLeast)

/-- Inputs [parent context, original child seed]. -/
def typedChildLeast (least : Program 3) (ty : Nat) : Program 2 :=
  .composition least ![.projection 0, literal 2 ty, .projection 1]

def typedChildAddress (least : Program 3) (ty : Nat) : Program 2 :=
  .composition addressEmitter ![.projection 0, literal 2 ty, afterPredecessor (typedChildLeast least ty)]

/-- The selected nonzero output is the first least-address run for the finite
type window. Inputs [parent context, original child seed]. A missing run has
output zero, which is not a sparse scalar address. -/
def childAddress (least : Program 3) : List Nat → Program 2
  | [] => constantZero 2
  | ty :: more => branch (typedChildLeast least ty) (childAddress least more)
      (typedChildAddress least ty)

/-- Inputs [original child seed, tail bag, parent context]. -/
def slotAddress (least : Program 3) (types : List Nat) : Program 3 :=
  .composition (childAddress least types) ![.projection 2, .projection 0]

def prependSlot (least : Program 3) (types : List Nat) : Program 3 :=
  let a := slotAddress least types
  branch a (.projection 1) (.composition consCode ![a, .projection 1])

def addressSlots (least : Program 3) (types : List Nat) : Program 2 :=
  listRec (constantZero 1) (prependSlot least types)

def candidateScratch (least : Program 3) (types : List Nat) (slots : Program 1) : Program 1 :=
  applyUnary sort
    (.composition (addressSlots least types) ![applyUnary parsedPayload slots, rawContext])

/-- Retain a bag only when every address passes the very same scalar checker
as the installed J presentation. Zero is the empty scratch bag. -/
def checkedScratch (scalar candidate : Program 1) : Program 1 :=
  branch (applyUnary (typedScratch scalar) candidate) (constantZero 1) candidate

def scratchBag (scalar : Program 1) (least : Program 3) (types : List Nat) (extras : Bool) : Program 1 :=
  checkedScratch scalar (candidateScratch least types (if extras then extraSlots else baseSlots))

def coordinateBag (scalar : Program 1) (least : Program 3) (types : List Nat) (extras : Bool) : Program 1 :=
  applyUnary repack (scratchBag scalar least types extras)

def slotMember (scratch : Program 1) : Program 2 :=
  .composition scratchMember ![.composition scratch (fun _ : Fin 1 => .projection 0), .projection 1]

/-- The installed argument proposition uses memberhood in either exact bag.
The type and position of an occurrence can be recovered from the slot map
and selected least run separately. -/
def constructorArgument (scalar : Program 1) (least : Program 3) (types : List Nat) : Program 2 :=
  branch (slotMember (scratchBag scalar least types false))
    (slotMember (scratchBag scalar least types true)) (literal 2 1)

def BagOutput : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (types : List Nat) (extras : Bool)
    (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x m : OTerm α) (goal : Formula α),
    Nonempty (Derivation body Γ (unary (coordinateBag scalar least types extras) m x)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation body Δ (unary (scratchBag scalar least types extras) scratch (x.relabel j))) →
      Nonempty (Derivation body Δ (unary parser (suc scratch) (m.relabel j))) →
      Nonempty (Derivation body Δ (unary (typedScratch scalar) (suc z) scratch)) →
      Nonempty (Derivation body Δ (goal.relabel j))) →
    Nonempty (Derivation body Γ goal)

def BagMemberArgument : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (types : List Nat) (extras : Bool)
    (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x scratch a : OTerm α),
    Nonempty (Derivation body Γ (unary (scratchBag scalar least types extras) scratch x)) →
    Nonempty (Derivation body Γ (memberGraph scratch a)) →
    Nonempty (Derivation body Γ (programGraph (constructorArgument scalar least types) (suc z) ![x, a]))

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

structure BagTotalRows (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop where
  baseTotal : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (baseOf Q (x.relabel j) m) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  extrasTotal : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (extrasOf Q (x.relabel j) m) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def ConstructorBagTotalRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (P : StackPrograms) (Q : ConstructorPrograms) (c : Nat),
    BagTotalRows A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
