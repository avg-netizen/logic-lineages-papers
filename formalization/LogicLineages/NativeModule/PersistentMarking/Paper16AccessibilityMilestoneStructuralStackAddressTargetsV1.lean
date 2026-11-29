module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Selected nonempty address substitution. The raw seed, target
lexical context, and least value are computed before the whole
target address is checked. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowFieldAlgorithm (unpack unpackNode)
open NumberedWindowPairAlgorithm (decode pair)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput)

def entryResult (entry : Nat) : Nat := ((decode entry.pred).map Prod.fst).getD 0

def contextEntryFits (target entry : Nat) : Bool :=
  if entry = 0 then false else
  match decode entry.pred with
  | none => false
  | some (ty, arg) =>
    match unpackNode arg with
    | none => false
    | some (tag, fields) =>
      tag == 3 && fields.length == 3 && fields.getD 0 0 == target && fields.getD 1 0 == ty

def contextPrepend (target entry : Nat) (rest : Option Nat) : Option Nat :=
  if contextEntryFits target entry then rest.map (fun tail => pair (entryResult entry) tail + 1)
  else none

/-- Every argument belongs to the same target context and has its
recorded binder type. The old context must be the exact extension of it
by these types in nearest-binder-first order. -/
def contextExtension (stack target : Nat) : Option Nat :=
  (unpack stack).bind (fun entries => entries.foldr (contextPrepend target) (some target))

def stackContextTest (stack source target : Nat) : Nat :=
  (contextExtension stack target == some source).toNat

def ConcreteStackContextProgram : Prop :=
  ∃ p : Program 3, ∀ e c d : Nat, evaluate p (e ::ᵥ c ::ᵥ d ::ᵥ nil) = stackContextTest e c d

def stackTargetContext : Program 3 :=
  atInput (applyUnary rawContext (applyUnary cellTail cellHead)) 0

def stackSelectedRaw (seed : Program 2) : Program 3 :=
  .composition seed ![.projection 0,atInput rawLeast 1]

def stackSelectedLeast (least : Program 3) (seed : Program 2) : Program 3 :=
  .composition least ![stackTargetContext,atInput rawResult 1,stackSelectedRaw seed]

def stackTargetSuccessor : Program 3 :=
  .composition .succ (fun _ : Fin 1 => atInput rawLeast 2)

def stackTargetAddress : Program 3 :=
  .composition addressEmitter ![stackTargetContext,atInput rawResult 1,atInput rawLeast 2]

def stackContextCall (guard : Program 3) : Program 3 :=
  .composition guard ![.projection 0,atInput rawContext 1,stackTargetContext]

def stackAddressCompare : Program 3 :=
  .composition equalityTest ![.projection 2,stackTargetAddress]

def stackLeastCompare (least : Program 3) (seed : Program 2) : Program 3 :=
  .composition equalityTest ![stackSelectedLeast least seed,stackTargetSuccessor]

def stackAddressCore (least : Program 3) (seed : Program 2) (guard : Program 3) : Program 3 :=
  conjunction (stackContextCall guard) (conjunction stackAddressCompare (stackLeastCompare least seed))

/-- The open reports on the same tape make the result address and
its actual selected least physically observable. -/
def StackAddressAcceptance : Prop :=
  ∀ (least : Program 3) (seed : Program 2) (guard : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (e q r source target ty raw selected child : OTerm α),
    Nonempty (Derivation B Γ (programGraph stackTargetContext target ![e,q,r])) →
    Nonempty (Derivation B Γ (programGraph rawContext source ![q])) →
    Nonempty (Derivation B Γ (programGraph rawResult ty ![q])) →
    Nonempty (Derivation B Γ (programGraph rawLeast raw ![q])) →
    Nonempty (Derivation B Γ (programGraph seed selected ![e,raw])) →
    Nonempty (Derivation B Γ (programGraph rawLeast child ![r])) →
    (Nonempty (Derivation B Γ (programGraph (stackAddressCore least seed guard) (suc z) ![e,q,r])) ↔
      Nonempty (Derivation B Γ (programGraph guard (suc z) ![e,source,target])) ∧
      Nonempty (Derivation B Γ (eqn r (addressTerm target ty child))) ∧
      Nonempty (Derivation B Γ (programGraph least (suc child) ![target,ty,selected])))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1
