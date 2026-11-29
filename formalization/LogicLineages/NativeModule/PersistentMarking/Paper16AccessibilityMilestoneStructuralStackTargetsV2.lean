module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanDefinitions

/-! Frozen arithmetic interface for typed stack construction and the
identity and atom laws. The nonempty substitution core is a program
parameter. The outer graph checks its output for carrier and atomic
shape, using the exact programs in the structural induction rows. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalLessThan (constantOne)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (atomSource bottomSource freeSource)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldCellTargets (certifiedCell)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepth)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms carrierOn instantiated)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- Stack cell `[(type, argument) :: rest]` in the original ordered field codec. -/
def pushValue : Program 4 :=
  consOf (consOf (.projection 0) (.projection 1)) (.projection 2)

def stackPush : Program 4 := .composition equalityTest ![.projection 3, pushValue]

def atInput (p : Program 1) (i : Fin 3) : Program 3 :=
  .composition p (fun _ : Fin 1 => .projection i)

def retainAtom (test : Program 1) : Program 3 :=
  branch (atInput test 1) (constantOne 3) (atInput test 2)

def stackGuard (scalar : Program 1) : Program 3 :=
  conjunction (atInput scalar 2) (conjunction (retainAtom freeSource) (retainAtom bottomSource))

def stackIdentity : Program 3 := .composition equalityTest ![.projection 1, .projection 2]

/-- At zero the result is the identical address. At a nonempty stack
the substitution core and the output guards must both succeed. -/
def stackInstance (scalar : Program 1) (core : Program 3) : Program 3 :=
  branch (.projection 0) stackIdentity (conjunction core (stackGuard scalar))

def structuralStack (scalar : Program 1) (core : Program 3)
    (head : Program 1) (argument : Program 2) : StackPrograms where
  depth := rawDepth
  inst := stackInstance scalar core
  push := stackPush
  empty := 0
  bound := atomSource 1 2
  head := head
  argument := argument

def StackPushEquation : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty u e out : OTerm α),
    Nonempty (Derivation B Γ (programGraph stackPush (suc z) ![ty,u,e,out])) ↔
      Nonempty (Derivation B Γ (eqn out (rawCons (rawCons ty u) e)))

def StackPushRead : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty u e out : OTerm α),
    Nonempty (Derivation B Γ (programGraph stackPush (suc z) ![ty,u,e,out])) →
    Nonempty (Derivation B Γ (certifiedCell out (rawCons ty u) e)) ∧
      Nonempty (Derivation B Γ (certifiedCell (rawCons ty u) ty u))

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

structure StackBoundaryRows (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop where
  instFree : ∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (atom freeSource q) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom freeSource r)
  instBottom : ∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (atom bottomSource q) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom bottomSource r)
  instEmpty : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (instantiated P (numeral P.empty) q q)
  emptyBound : ∀ (α : Type) (Γ : List (Formula α)) (b w : OTerm α),
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (instantiated P (numeral P.empty) b w) →
    D A.presentation c Γ (carrierOn A c w) ∧ D A.presentation c Γ (atom P.bound w)

def ConcreteStackBoundaryRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (core : Program 3) (head : Program 1) (argument : Program 2),
    StackBoundaryRows A c (structuralStack A.scalar core head argument)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTargetsV2
