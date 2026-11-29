module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! The literal target SHA-256 is
`4685d9e0c536312500175c1a816a39b8a6ff37faf9dc48732a8b9961c7cc909f`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue outputTransport valueUnique programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalNumericIteration (repeatProgram repeatGraph)
open ID1Completion.InternalNumericIterationProof (frontSuccForward frontSuccBackward)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary rawConsRename)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2 (exact_StackMatrixBoundAtZero)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem reports (p q : Program 2) (x y : OTerm α) (tape : Fin 2 → OTerm α)
    (left : G B Γ p x tape) (right : G B Γ q y tape) :
    ∀ i, G B Γ ((![p,q] : Fin 2 → Program 2) i) ((![x,y] : Fin 2 → OTerm α) i) tape := by
  intro i
  exact Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i

private theorem seedRead (p : Program 1) (i : Fin 2) (out : OTerm α)
    (xs : Fin 2 → OTerm α) (held : Nonempty (Derivation B Γ (unary p out (xs i)))) :
    G B Γ (seedInput p i) out xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem readCursor (stack ty idx state : OTerm α) :
    G B Γ stackCursor state ![stack,boundTerm ty idx] ↔
      Nonempty (Derivation B Γ (repeatGraph cursorStep state idx (rawCons stack z))) := by
  let xs : Fin 2 → OTerm α := ![stack,boundTerm ty idx]
  have index := seedRead (field 1) 1 idx xs (exact_OpenBoundRead (B := B) (Γ := Γ) ty idx).2.2
  have start : G B Γ cursorInitial (rawCons stack z) xs :=
    consOfGraph (.projection 0) (constantZero 2) stack z xs (projectionValue 0 xs) (constantZeroValue xs)
  let records := reports (seedInput (field 1) 1) cursorInitial idx (rawCons stack z) xs index start
  exact ⟨fun run => compositionRecover (repeatProgram cursorStep) ![seedInput (field 1) 1,cursorInitial]
      state xs ![idx,rawCons stack z] run records,
    fun repeated => compositionValue (repeatProgram cursorStep) ![seedInput (field 1) 1,cursorInitial]
      state xs ![idx,rawCons stack z] repeated records⟩

private theorem chooseBound (seed : Program 2) (stack ty idx out : OTerm α) :
    G B Γ (cursorSeed seed) out ![stack,boundTerm ty idx] ↔
      G B Γ cursorBoundSeed out ![stack,boundTerm ty idx] := by
  let xs : Fin 2 → OTerm α := ![stack,boundTerm ty idx]
  have recognized := seedRead boundShape 1 (suc z) xs (exact_OpenBoundRead (B := B) (Γ := Γ) ty idx).1
  exact ⟨successorBranchElim (seedInput boundShape 1) seed cursorBoundSeed out z xs recognized,
    successorBranchIntro (seedInput boundShape 1) seed cursorBoundSeed out z xs recognized⟩

private theorem emitAtCursor (stack ty idx state out : OTerm α)
    (found : G B Γ stackCursor state ![stack,boundTerm ty idx]) :
    G B Γ cursorBoundSeed out ![stack,boundTerm ty idx] ↔
      G B Γ emitBoundCursor out ![state,ty] := by
  let xs : Fin 2 → OTerm α := ![stack,boundTerm ty idx]
  have typeRead := seedRead (field 0) 1 ty xs (exact_OpenBoundRead (B := B) (Γ := Γ) ty idx).2.1
  let inputs := reports stackCursor (seedInput (field 0) 1) state ty xs found typeRead
  exact ⟨fun run => compositionRecover emitBoundCursor ![stackCursor,seedInput (field 0) 1]
      out xs ![state,ty] run inputs,
    fun emitted => compositionValue emitBoundCursor ![stackCursor,seedInput (field 0) 1]
      out xs ![state,ty] emitted inputs⟩

private theorem emit (ty idx : OTerm α) :
    G B Γ emitBoundCursor (boundTerm ty idx) ![rawCons z idx,ty] := by
  let state := rawCons z idx
  let xs : Fin 2 → OTerm α := ![state,ty]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) z idx
  have zero := seedRead cellHead 0 z xs ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have index := seedRead cellTail 0 idx xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  have last := consOfGraph (seedInput cellTail 0) (constantZero 2) idx z xs index (constantZeroValue xs)
  have middle := consOfGraph (.projection 1) _ ty (rawCons idx z) xs (projectionValue 1 xs) last
  have raw : G B Γ cursorBoundTerm (boundTerm ty idx) xs :=
    consOfGraph (literal 2 1) _ (numeral 1) (rawCons ty (rawCons idx z)) xs (literalGraph 1 xs) middle
  exact zeroBranchIntro (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm
    (boundTerm ty idx) xs zero raw

theorem exact_RawStackCursor : RawStackCursor := by
  intro B α Γ entries ty idx state
  exact readCursor entries ty idx state

theorem exact_MatrixBoundZeroExhausted : MatrixBoundZeroExhausted := by
  intro H B α Γ entries ty idx excess run
  let seed := constantZero 2
  let state := rawCons z excess
  let out := boundTerm ty excess
  have cursor := (readCursor entries ty idx state).mpr run
  have base := (emitAtCursor entries ty idx state out cursor).mpr (emit ty excess)
  exact (exact_StackMatrixBoundAtZero H seed B α Γ entries ty idx out).mpr
    ((chooseBound seed entries ty idx out).mpr base)

theorem exact_MatrixBoundZeroHit : MatrixBoundZeroHit := by
  intro H B α Γ entries ty idx store addr rest raw run chosen
  let seed := constantZero 2
  let entry := rawCons store addr
  let stack := rawCons entry rest
  let state := rawCons stack z
  let xs : Fin 2 → OTerm α := ![state,ty]
  have cursor := (readCursor entries ty idx state).mpr run
  obtain ⟨read⟩ := canonicalCell (body := B) (Γ := Γ) stack z
  obtain ⟨outer⟩ := canonicalCell (body := B) (Γ := Γ) entry rest
  obtain ⟨inner⟩ := canonicalCell (body := B) (Γ := Γ) store addr
  have current : Nonempty (Derivation B Γ (unary cellHead stack state)) :=
    ⟨.conjunctionLeft (.conjunctionRight read)⟩
  have picked : Nonempty (Derivation B Γ (unary boundArgumentAddress addr stack)) :=
    makeUnary cellTail cellHead addr stack entry
      ⟨.conjunctionRight (.conjunctionRight inner)⟩
      ⟨.conjunctionLeft (.conjunctionRight outer)⟩
  have observed := makeUnary rawLeast boundArgumentAddress raw stack addr chosen picked
  have argument := makeUnary (applyUnary rawLeast boundArgumentAddress) cellHead raw state stack observed current
  have stored : G B Γ cursorInsertedTerm raw xs := seedRead _ 0 raw xs argument
  have control := seedRead cellHead 0 stack xs current
  have emitted : G B Γ emitBoundCursor raw xs :=
    successorBranchIntro (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm raw _ xs control stored
  have base := (emitAtCursor entries ty idx state raw cursor).mpr emitted
  exact (exact_StackMatrixBoundAtZero H seed B α Γ entries ty idx raw).mpr
    ((chooseBound seed entries ty idx raw).mpr base)

#print axioms exact_RawStackCursor
#print axioms exact_MatrixBoundZeroExhausted
#print axioms exact_MatrixBoundZeroHit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorProofV1
