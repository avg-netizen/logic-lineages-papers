module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof

/-! Physical raw seed branches for an exact pushed stack cell. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape boundLowerCode)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1 (stackAddressCore)

/-- The given unary computation is performed on one of the two literal inputs. -/
def seedInput (p : Program 1) (i : Fin 2) : Program 2 :=
  .composition p (fun _ : Fin 1 => .projection i)

def boundArgumentAddress : Program 1 :=
  applyUnary cellTail cellHead

def boundArgumentRaw : Program 2 :=
  seedInput (applyUnary rawLeast boundArgumentAddress) 0

def boundPredecessorRaw : Program 2 :=
  .composition boundLowerCode ![constantZero 2,constantZero 2,.projection 1]

def olderBoundRaw (seed : Program 2) : Program 2 :=
  .composition seed ![seedInput cellTail 0,boundPredecessorRaw]

def pushedBoundRaw (seed : Program 2) : Program 2 :=
  branch (seedInput (field 1) 1) boundArgumentRaw (olderBoundRaw seed)

def boundSeed (seed : Program 2) : Program 2 :=
  branch (seedInput boundShape 1) seed
    (branch (seedInput cellGood 0) seed (pushedBoundRaw seed))

def boundAddressCore (least : Program 3) (seed : Program 2) (guard : Program 3) : Program 3 :=
  stackAddressCore least (boundSeed seed) guard

abbrev G (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) {n : Nat}
    (p : Program n) (out : OTerm α) (xs : Fin n → OTerm α) :=
  Nonempty (Derivation B Γ (programGraph p out xs))

/-- The actual branch uses the newest argument's raw value at index zero. -/
def BoundSeedNewest : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u e raw out : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast raw u)) →
    (G B Γ (boundSeed seed) out ![rawCons (rawCons ty u) e,boundTerm ty z] ↔
      Nonempty (Derivation B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn out raw)))

/-- A successor index physically reads the old stack and the rebuilt bound node. -/
def BoundSeedOlder : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entryTy boundTy u e index out : OTerm α),
    G B Γ (boundSeed seed) out ![rawCons (rawCons entryTy u) e,boundTerm boundTy (suc index)] ↔
      G B Γ seed out ![e,boundTerm boundTy index]

/-- Each unrelated raw constructor continues through the same seed. -/
def BoundSeedOther : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (e raw out : OTerm α),
    Nonempty (Derivation B Γ (unary boundShape z raw)) →
    (G B Γ (boundSeed seed) out ![e,raw] ↔ G B Γ seed out ![e,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
