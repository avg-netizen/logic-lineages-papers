module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! The literal target SHA-256 is
`4aa0027d0c7dcee682d3aa68b4b8940fe8364c80e4ad1a9f5e2acf368fe96f9d`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorProofV1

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

private theorem cursorStepPush (arg old : OTerm α) :
    G B Γ cursorStep (rawCons old z) ![rawCons (rawCons arg old) z] := by
  let stack := rawCons arg old
  let state := rawCons stack z
  obtain ⟨held⟩ := canonicalCell (body := B) (Γ := Γ) stack z
  obtain ⟨stackRead⟩ := canonicalCell (body := B) (Γ := Γ) arg old
  have head : Nonempty (Derivation B Γ (unary cellHead stack state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight held)⟩
  have tail : Nonempty (Derivation B Γ (unary cellTail z state)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight held)⟩
  have pop : Nonempty (Derivation B Γ (unary (applyUnary cellTail cellHead) old state)) :=
    makeUnary cellTail cellHead old state stack
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight stackRead)⟩ head
  exact successorBranchIntro cellHead (consOf (constantZero 1) (applyUnary .succ cellTail))
    (consOf (applyUnary cellTail cellHead) cellTail) (rawCons old z) _ ![state] head
    (consOfGraph (applyUnary cellTail cellHead) cellTail old z ![state] pop tail)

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

theorem exact_StackCursorShift : StackCursorShift := by
  intro B α Γ entryTy arg old ty idx state
  let entry := rawCons entryTy arg
  let stack := rawCons entry old
  have one := cursorStepPush (B := B) (Γ := Γ) entry old
  constructor
  · intro held
    exact (readCursor old ty idx state).mpr
      (frontSuccForward cursorStep idx state (rawCons stack z) (rawCons old z) one
        ((readCursor stack ty (suc idx) state).mp held))
  · intro held
    exact (readCursor stack ty (suc idx) state).mpr
      (frontSuccBackward cursorStep idx state (rawCons stack z) (rawCons old z) one
        ((readCursor old ty idx state).mp held))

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

theorem exact_CursorSeedOlder : CursorSeedOlder := by
  intro seed B α Γ entryTy arg old ty idx out
  let entry := rawCons entryTy arg
  let stack := rawCons entry old
  have forward : G B Γ cursorBoundSeed out ![stack,boundTerm ty (suc idx)] →
      G B Γ cursorBoundSeed out ![old,boundTerm ty idx] := by
    intro held
    apply programCases stackCursor ![old,boundTerm ty idx]
      (programGraph cursorBoundSeed out ![old,boundTerm ty idx])
    intro β j Δ state keep got
    simp only [binaryInputsRename,boundTermRename] at got
    simp only [programRename,binaryInputsRename,boundTermRename]
    have transported := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,boundTermRename,stack,entry,rawConsRename,sucRelabel] at transported
    have shift := exact_StackCursorShift B β Δ (entryTy.relabel j) (arg.relabel j)
      (old.relabel j) (ty.relabel j) (idx.relabel j) state
    have image := (emitAtCursor _ _ _ state (out.relabel j) (shift.mpr got)).mp transported
    exact (emitAtCursor _ _ _ state (out.relabel j) got).mpr image
  have backward : G B Γ cursorBoundSeed out ![old,boundTerm ty idx] →
      G B Γ cursorBoundSeed out ![stack,boundTerm ty (suc idx)] := by
    intro held
    apply programCases stackCursor ![old,boundTerm ty idx]
      (programGraph cursorBoundSeed out ![stack,boundTerm ty (suc idx)])
    intro β j Δ state keep got
    simp only [binaryInputsRename,boundTermRename] at got
    simp only [programRename,binaryInputsRename,boundTermRename,stack,entry,rawConsRename,sucRelabel]
    have transported := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,boundTermRename] at transported
    have shift := exact_StackCursorShift B β Δ (entryTy.relabel j) (arg.relabel j)
      (old.relabel j) (ty.relabel j) (idx.relabel j) state
    have image := (emitAtCursor _ _ _ state (out.relabel j) got).mp transported
    exact (emitAtCursor _ _ _ state (out.relabel j) (shift.mpr got)).mpr image
  exact ⟨fun h => (chooseBound seed old ty idx out).mpr
      (forward ((chooseBound seed stack ty (suc idx) out).mp h)),
    fun h => (chooseBound seed stack ty (suc idx) out).mpr
      (backward ((chooseBound seed old ty idx out).mp h))⟩

theorem exact_CursorSeedNewest : CursorSeedNewest := by
  intro seed B α Γ ty u e raw out given
  let entry := rawCons ty u
  let stack := rawCons entry e
  let state := rawCons stack z
  let xs : Fin 2 → OTerm α := ![state,ty]
  have found : G B Γ stackCursor state ![stack,boundTerm ty z] :=
    (readCursor stack ty z state).mpr (repeatZeroValue cursorStep state)
  obtain ⟨read⟩ := canonicalCell (body := B) (Γ := Γ) stack z
  obtain ⟨outer⟩ := canonicalCell (body := B) (Γ := Γ) entry e
  obtain ⟨inner⟩ := canonicalCell (body := B) (Γ := Γ) ty u
  have source : Nonempty (Derivation B Γ (unary cellHead stack state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight read)⟩
  have addr : Nonempty (Derivation B Γ (unary boundArgumentAddress u stack)) :=
    makeUnary cellTail cellHead u stack entry
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight inner)⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight outer)⟩
  have rawAddr := makeUnary rawLeast boundArgumentAddress raw stack u given addr
  have readRaw := makeUnary (applyUnary rawLeast boundArgumentAddress) cellHead raw state stack rawAddr source
  have actual : G B Γ cursorInsertedTerm raw xs := seedRead _ 0 raw xs readRaw
  have control := seedRead cellHead 0 stack xs source
  have emitted : G B Γ emitBoundCursor raw xs :=
    successorBranchIntro (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm raw _ xs control actual
  have value := (chooseBound seed stack ty z raw).mpr ((emitAtCursor stack ty z state raw found).mpr emitted)
  exact ⟨fun held => valueUnique (cursorSeed seed) out raw ![stack,boundTerm ty z] held value,
    fun same => outputTransport (cursorSeed seed) raw out ![stack,boundTerm ty z] (same.map symm) value⟩

theorem exact_CursorSeedOther : CursorSeedOther := by
  intro seed B α Γ e raw out no
  let xs : Fin 2 → OTerm α := ![e,raw]
  have selector := seedRead boundShape 1 z xs no
  exact ⟨zeroBranchElim (seedInput boundShape 1) seed cursorBoundSeed out xs selector,
    zeroBranchIntro (seedInput boundShape 1) seed cursorBoundSeed out xs selector⟩

#print axioms exact_StackCursorShift
#print axioms exact_CursorSeedOlder
#print axioms exact_CursorSeedNewest
#print axioms exact_CursorSeedOther

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorProofV1
