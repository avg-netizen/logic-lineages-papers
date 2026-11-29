module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Exact cursor retaping at an arbitrary symbolic binder distance.
Frozen target SHA-256 `0bf99aa3fa81c93d0b9adc228f73bfbf9cdec546a5b0dbf8a7b0994603d2d402`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAdditionLawsProof (leftSuccessor)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalEqualityTestSubtractionSupportProof (subTransport)
open ID1Completion.InternalEqualityTestSubtractionProof (actualOriginalSubtractionDiagonal subtractSelf)
open ID1Completion.InternalNumericIteration (repeatGraph repeatProgram)
open ID1Completion.InternalNumericIterationProof (frontSuccForward frontSuccBackward)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue repeatZeroRecover)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addSucc)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2 (exact_MatrixSlotCursor)
open Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem firstEntry (entry old : OTerm α) :
    G B Γ cursorStep (rawCons old z) ![rawCons (rawCons entry old) z] := by
  let stack := rawCons entry old
  let state := rawCons stack z
  obtain ⟨view⟩ := canonicalCell (body := B) (Γ := Γ) stack z
  obtain ⟨head⟩ := canonicalCell (body := B) (Γ := Γ) entry old
  have part : Nonempty (Derivation B Γ (unary cellHead stack state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight view)⟩
  have count : Nonempty (Derivation B Γ (unary cellTail z state)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight view)⟩
  have pop : Nonempty (Derivation B Γ (unary (applyUnary cellTail cellHead) old state)) :=
    makeUnary cellTail cellHead old state stack
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight head)⟩ part
  exact successorBranchIntro cellHead (consOf (constantZero 1) (applyUnary .succ cellTail))
    (consOf (applyUnary cellTail cellHead) cellTail) (rawCons old z) _ ![state] part
    (consOfGraph (applyUnary cellTail cellHead) cellTail old z ![state] pop count)

theorem exact_CursorRepeatAcrossPush : CursorRepeatAcrossPush := by
  intro B α Γ entry old count out
  let original := rawCons old z
  let pushed := rawCons (rawCons entry old) z
  have moved := firstEntry (B := B) (Γ := Γ) entry old
  exact ⟨frontSuccBackward cursorStep count out pushed original moved,
    frontSuccForward cursorStep count out pushed original moved⟩

theorem exact_MatrixPushCursorAgreement : MatrixPushCursorAgreement := by
  intro B α Γ entry old depth ty index gap state atIndex
  let add := @OrdinaryArithmetic.addTerm α
  have before : G B Γ subtract gap ![suc depth,add (suc depth) gap] :=
    (actualOriginalSubtractionDiagonal B α (suc depth) gap).map (fun d => weakenClosed d Γ)
  have after : G B Γ subtract (suc gap) ![depth,add depth (suc gap)] :=
    (actualOriginalSubtractionDiagonal B α depth (suc gap)).map (fun d => weakenClosed d Γ)
  have retape := atIndex.map (fun e =>
    trans e (trans (leftSuccessor depth gap) (symm (addSucc depth gap))))
  have oldCount : G B Γ subtract gap ![suc depth,index] :=
    subTransport gap (suc depth) (add (suc depth) gap) (suc depth) index
      ⟨refl _⟩ (atIndex.map symm) before
  have newCount : G B Γ subtract (suc gap) ![depth,index] :=
    subTransport (suc gap) depth (add depth (suc gap)) depth index
      ⟨refl _⟩ (retape.map symm) after
  exact (exact_MatrixSlotCursor B α Γ old (suc depth) ty index gap state oldCount).trans
    ((exact_CursorRepeatAcrossPush B α Γ entry old gap state).trans
      (exact_MatrixSlotCursor B α Γ (rawCons entry old) depth ty index (suc gap) state newCount).symm)

theorem exact_MatrixPushCursorNewest : MatrixPushCursorNewest := by
  intro B α Γ entries depth ty state
  let start := rawCons entries z
  apply (exact_MatrixSlotCursor B α Γ entries depth ty depth z state (subtractSelf depth)).trans
  exact ⟨repeatZeroRecover cursorStep state start,
    fun h => outputTransport (repeatProgram cursorStep) start state ![z,start] (h.map symm)
      (repeatZeroValue cursorStep start)⟩

#print axioms exact_CursorRepeatAcrossPush
#print axioms exact_MatrixPushCursorAgreement
#print axioms exact_MatrixPushCursorNewest

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1
