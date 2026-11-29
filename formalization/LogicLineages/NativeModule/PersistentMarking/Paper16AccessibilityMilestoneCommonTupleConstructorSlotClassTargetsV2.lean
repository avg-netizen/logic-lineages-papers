module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1

/-! A physical sparse argument-list witness carries both parent Q and
its unchanged L value while the actual child class rounds advance. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open SourceComputabilityFormulaSupportProof (existsOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def slotObservationRow {α : Type} (Q L : Program 3) (numbered extras : Bool)
    (ctx parentTy head writtenTy stamp fixed front tail child value : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  let args : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let parent := slotParent numbered extras (head.relabel j) (writtenTy.relabel j)
    (stamp.relabel j) (fixed.relabel j) args
  programGraph sparsePrepend args ![front.relabel j,rawCons (child.relabel j) (tail.relabel j)] ⊓
    (windowAt Q (ctx.relabel j) (parentTy.relabel j) parent ⊓
      programGraph L (value.relabel j) ![ctx.relabel j,parentTy.relabel j,parent])

def slotObserved {α : Type} (Q L : Program 3) (numbered extras : Bool)
    (ctx parentTy head writtenTy stamp fixed front tail child value : OTerm α) : Formula α :=
  existsOne (slotObservationRow Q L numbered extras ctx parentTy head writtenTy stamp fixed front tail child value)

def slotMotive {α : Type} (Q L : Program 3) (numbered extras : Bool)
    (ctx parentTy head writtenTy stamp fixed front tail value : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  slotObserved Q L numbered extras (ctx.relabel j) (parentTy.relabel j) (head.relabel j)
    (writtenTy.relabel j) (stamp.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j)
    (.var (.inr 0)) (value.relabel j)

def SlotObservationStepAt {α : Type} (E : Program 4) (Q L : Program 3)
    (B : Positive (Fin 1)) (Γ : List (Formula α)) (numbered extras : Bool)
    (ctx childTy parentTy head writtenTy stamp fixed front tail value : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (x y args args' : OTerm β),
    (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
    let fromParent := slotParent numbered extras (head.relabel j) (writtenTy.relabel j)
      (stamp.relabel j) (fixed.relabel j) args
    let toParent := slotParent numbered extras (head.relabel j) (writtenTy.relabel j)
      (stamp.relabel j) (fixed.relabel j) args'
    D B Δ (acceptEdge E (ctx.relabel j) (childTy.relabel j) x y) →
    G B Δ sparsePrepend args ![front.relabel j,rawCons x (tail.relabel j)] →
    G B Δ sparsePrepend args' ![front.relabel j,rawCons y (tail.relabel j)] →
    D B Δ (windowAt Q (ctx.relabel j) (parentTy.relabel j) fromParent) →
    G B Δ L (value.relabel j) ![ctx.relabel j,parentTy.relabel j,fromParent] →
    D B Δ (windowAt Q (ctx.relabel j) (parentTy.relabel j) toParent) ∧
      G B Δ L (value.relabel j) ![ctx.relabel j,parentTy.relabel j,toParent]

def SlotGraphClassTransport : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (Q L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (numbered extras : Bool)
    (ctx childTy parentTy head writtenTy stamp fixed front tail seed chosen value args args' : OTerm α),
    SlotObservationStepAt E Q L B Γ numbered extras ctx childTy parentTy head writtenTy stamp fixed front tail value →
    D B Γ (windowAt Q ctx parentTy (slotParent numbered extras head writtenTy stamp fixed args)) →
    G B Γ sparsePrepend args ![front,rawCons seed tail] →
    G B Γ L value ![ctx,parentTy,slotParent numbered extras head writtenTy stamp fixed args] →
    D B Γ (leastOnGraph C E s ctx childTy seed chosen) →
    G B Γ sparsePrepend args' ![front,rawCons chosen tail] →
    D B Γ (windowAt Q ctx parentTy (slotParent numbered extras head writtenTy stamp fixed args')) ∧
      G B Γ L value ![ctx,parentTy,slotParent numbered extras head writtenTy stamp fixed args']

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2
