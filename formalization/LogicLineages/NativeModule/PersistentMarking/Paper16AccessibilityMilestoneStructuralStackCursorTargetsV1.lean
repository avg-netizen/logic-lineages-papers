module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationDefinitions

/-! A bound seed's transition keeps the suffix of the original stack
and the excess index already spent after exhaustion. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatProgram repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput boundArgumentAddress)

def cursorInitial : Program 2 := consOf (.projection 0) (constantZero 2)

def cursorStep : Program 1 :=
  branch cellHead
    (consOf (constantZero 1) (applyUnary .succ cellTail))
    (consOf (applyUnary cellTail cellHead) cellTail)

def stackCursor : Program 2 :=
  .composition (repeatProgram cursorStep) ![seedInput (field 1) 1,cursorInitial]

def cursorBoundTerm : Program 2 :=
  consOf (literal 2 1)
    (consOf (.projection 1) (consOf (seedInput cellTail 0) (constantZero 2)))

def cursorInsertedTerm : Program 2 :=
  seedInput (applyUnary (applyUnary rawLeast boundArgumentAddress) cellHead) 0

def emitBoundCursor : Program 2 :=
  branch (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm

def cursorBoundSeed : Program 2 :=
  .composition emitBoundCursor ![stackCursor,seedInput (field 0) 1]

def cursorSeed (seed : Program 2) : Program 2 :=
  branch (seedInput boundShape 1) seed cursorBoundSeed

def StackCursorShift : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entryTy arg old ty idx state : OTerm α),
    G B Γ stackCursor state ![rawCons (rawCons entryTy arg) old,boundTerm ty (suc idx)] ↔
      G B Γ stackCursor state ![old,boundTerm ty idx]

def CursorSeedOlder : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entryTy arg old ty idx out : OTerm α),
    G B Γ (cursorSeed seed) out ![rawCons (rawCons entryTy arg) old,boundTerm ty (suc idx)] ↔
      G B Γ (cursorSeed seed) out ![old,boundTerm ty idx]

def CursorSeedNewest : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u e raw out : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast raw u)) →
    (G B Γ (cursorSeed seed) out ![rawCons (rawCons ty u) e,boundTerm ty z] ↔
      Nonempty (Derivation B Γ (eqn out raw)))

def CursorSeedOther : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (e raw out : OTerm α),
    Nonempty (Derivation B Γ (unary boundShape z raw)) →
    (G B Γ (cursorSeed seed) out ![e,raw] ↔ G B Γ seed out ![e,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
