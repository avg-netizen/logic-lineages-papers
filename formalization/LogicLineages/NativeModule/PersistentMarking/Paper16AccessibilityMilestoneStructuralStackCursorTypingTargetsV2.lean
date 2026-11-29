module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

/-! The actual cursor either reaches a typed substitution entry or a genuine remaining lexical slot. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame typedFrameEntry)

def cursorExhaustedRow {α : Type} (dst ty state excess : OTerm α) : Formula α :=
  eqn state (rawCons z excess) ⊓ programGraph slotCheck (suc z) ![excess,dst,ty]

def cursorMatchedRow {α : Type} (scalar : Program 1) (dst ty state arg rest srcTail : OTerm α) : Formula α :=
  eqn state (rawCons (rawCons (rawCons ty arg) rest) z) ⊓
    (programGraph (typedFrameEntry scalar) (suc z) ![rawCons ty arg,suc srcTail,dst] ⊓
      programGraph scalar (suc z) ![arg])

def cursorExhaustedBody {α : Type} (dst ty state : OTerm α) : Formula (α ⊕ Fin 1) :=
  cursorExhaustedRow (dst.relabel Sum.inl) (ty.relabel Sum.inl) (state.relabel Sum.inl) (.var (.inr 0))

def cursorMatchedBody {α : Type} (scalar : Program 1) (dst ty state : OTerm α) : Formula (α ⊕ Fin 3) :=
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  cursorMatchedRow scalar (dst.relabel Sum.inl) (ty.relabel Sum.inl) (state.relabel Sum.inl) (v 0) (v 1) (v 2)

def cursorTypingResult {α : Type} (scalar : Program 1) (dst ty state : OTerm α) : Formula α :=
  block (cursorExhaustedBody dst ty state) ⊔ block (cursorMatchedBody scalar dst ty state)

def cursorTypingInputs {α : Type} (scalar : Program 1) (index src dst entries ty state : OTerm α) : Formula α :=
  programGraph (checkedFrame scalar) (suc z) ![frameTerm src dst entries] ⊓
    (programGraph slotCheck (suc z) ![index,src,ty] ⊓
      repeatGraph cursorStep state index (rawCons entries z))

def cursorTypingRow {α : Type} (scalar : Program 1) (index src dst entries ty state : OTerm α) : Formula α :=
  (cursorTypingInputs scalar index src dst entries ty state).imp (cursorTypingResult scalar dst ty state)

def cursorTypingBody {α : Type} (scalar : Program 1) (index : OTerm α) : Formula (α ⊕ Fin 5) :=
  let v : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  cursorTypingRow scalar (index.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3) (v 4)

def cursorTypingAt {α : Type} (scalar : Program 1) (index : OTerm α) : Formula α :=
  allBlock (cursorTypingBody scalar index)

def OpenCursorTyping : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (index : OTerm α),
    Nonempty (Derivation B Γ (cursorTypingAt scalar index))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2
