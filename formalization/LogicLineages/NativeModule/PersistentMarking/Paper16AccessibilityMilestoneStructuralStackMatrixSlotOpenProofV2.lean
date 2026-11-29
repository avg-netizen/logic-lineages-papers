module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Open cursor and callback equations on the simultaneous matrix tape.
Frozen target SHA-256 `39e998e70dfefa275c02514a2c0bdfc789bcb5c3fd95563d2aaf09e9be383f8c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalArithmeticProgramsSupportProof (additionValue)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique outputTransport)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalNumericIteration (repeatProgram)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (readBoundComparison)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev D (f : Formula α) := Nonempty (Derivation B Γ f)
private abbrev tape (entries d ty i : OTerm α) : Fin 3 → OTerm α := ![entries,d,boundTerm ty i]

private theorem calls {n : Nat} (p q : Program n) (left right : OTerm α) (xs : Fin n → OTerm α)
    (hp : G B Γ p left xs) (hq : G B Γ q right xs) :
    ∀ i, G B Γ ((![p,q] : Fin 2 → Program n) i) ((![left,right] : Fin 2 → OTerm α) i) xs := by
  intro i
  exact Fin.cases hp (Fin.cases hq (fun j => Fin.elim0 j)) i

private theorem after {n : Nat} (p : Program 1) (q : Program n) (result value : OTerm α)
    (xs : Fin n → OTerm α) (outer : G B Γ p result ![value]) (inner : G B Γ q value xs) :
    G B Γ (callOne p q) result xs := by
  apply compositionValue p (fun _ : Fin 1 => q) result xs ![value] outer
  intro i
  obtain rfl := Fin.eq_zero i
  exact inner

private theorem outputOf {n : Nat} (p : Program n) (xs : Fin n → OTerm α) (out want : OTerm α)
    (found : G B Γ p want xs) : G B Γ p out xs ↔ D (B := B) (Γ := Γ) (eqn out want) :=
  ⟨fun h => valueUnique p out want xs h found,
    fun h => outputTransport p want out xs (h.map symm) found⟩

theorem exact_MatrixSlotCursor : MatrixSlotCursor := by
  intro B α Γ e d ty i count state delta
  let xs := tape e d ty i
  let N := binary subtract (.projection 1) (stackField 1)
  have idx : G B Γ (stackField 1) i xs :=
    onTape _ 2 i xs (exact_OpenBoundRead (B := B) (Γ := Γ) ty i).2.2
  have counted : G B Γ N count xs :=
    compositionValue subtract ![.projection 1,stackField 1] count xs ![d,i] delta
      (calls (.projection 1) (stackField 1) d i xs (projectionValue 1 xs) idx)
  have init : G B Γ matrixStackInitial (rawCons e z) xs :=
    consOfGraph (.projection 0) (constantZero 3) e z xs (projectionValue 0 xs) (constantZeroValue xs)
  have rows := calls N matrixStackInitial count (rawCons e z) xs counted init
  exact ⟨fun h => compositionRecover (repeatProgram cursorStep) ![N,matrixStackInitial]
      state xs ![count,rawCons e z] h rows,
    fun h => compositionValue (repeatProgram cursorStep) ![N,matrixStackInitial]
      state xs ![count,rawCons e z] h rows⟩

private theorem atDepth (H : Program 2) (e d ty i result : OTerm α) :
    G B Γ (stackMatrixBound H) result (tape e (suc d) ty i) ↔
      G B Γ (matrixBoundAtDepth H) result (tape e (suc d) ty i) := by
  let xs := tape e (suc d) ty i
  exact ⟨successorBranchElim (.projection 1) stackBoundZero (matrixBoundAtDepth H)
      result d xs (projectionValue 1 xs),
    successorBranchIntro (.projection 1) stackBoundZero (matrixBoundAtDepth H)
      result d xs (projectionValue 1 xs)⟩

private abbrev comparison : Program 3 := binary ltTest (stackField 1) (.projection 1)
private abbrev retained : Program 3 := callOne .succ (.projection 2)
private abbrev insert (H : Program 2) : Program 3 := .composition H ![matrixStackArg,.projection 1]
private abbrev observe (H : Program 2) : Program 3 := branch matrixStackRemaining matrixUnboundSeed (insert H)

theorem exact_MatrixSlotLocal : MatrixSlotLocal := by
  intro H B α Γ e d ty i result smaller
  let xs := tape e (suc d) ty i
  have bit : G B Γ comparison (suc z) xs :=
    readBoundComparison ltTest e (suc d) ty i (suc z) (acceptOfLess i (suc d) smaller)
  have selected : G B Γ (matrixBoundAtDepth H) result xs ↔ G B Γ retained result xs :=
    ⟨successorBranchElim comparison (observe H) retained result z xs bit,
      successorBranchIntro comparison (observe H) retained result z xs bit⟩
  have known : G B Γ retained (suc (boundTerm ty i)) xs :=
    after .succ (.projection 2) _ (boundTerm ty i) xs (successorValue ![boundTerm ty i]) (projectionValue 2 xs)
  exact (atDepth H e d ty i result).trans (selected.trans (outputOf retained xs result _ known))

private theorem pastDepth (H : Program 2) (e d ty i result : OTerm α)
    (outside : G B Γ ltTest z ![i,suc d]) :
    G B Γ (stackMatrixBound H) result (tape e (suc d) ty i) ↔
      G B Γ (observe H) result (tape e (suc d) ty i) := by
  let xs := tape e (suc d) ty i
  have bit : G B Γ comparison z xs := readBoundComparison ltTest e (suc d) ty i z outside
  exact (atDepth H e d ty i result).trans
    ⟨zeroBranchElim comparison (observe H) retained result xs bit,
      zeroBranchIntro comparison (observe H) retained result xs bit⟩

private theorem fields (e d ty i remaining excess : OTerm α)
    (cursor : G B Γ stackAfterLocal (rawCons remaining excess) (tape e d ty i)) :
    G B Γ matrixStackRemaining remaining (tape e d ty i) ∧
      G B Γ matrixStackExcess excess (tape e d ty i) := by
  let xs := tape e d ty i
  let cell := rawCons remaining excess
  obtain ⟨row⟩ := canonicalCell (body := B) (Γ := Γ) remaining excess
  exact ⟨after cellHead stackAfterLocal remaining cell xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight row)⟩ cursor,
    after cellTail stackAfterLocal excess cell xs
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight row)⟩ cursor⟩

theorem exact_MatrixSlotExhausted : MatrixSlotExhausted := by
  intro H B α Γ e d ty i excess result outside cursor
  let xs := tape e (suc d) ty i
  obtain ⟨left,right⟩ := fields e (suc d) ty i z excess cursor
  have sel : G B Γ (observe H) result xs ↔ G B Γ matrixUnboundSeed result xs :=
    ⟨zeroBranchElim matrixStackRemaining matrixUnboundSeed (insert H) result xs left,
      zeroBranchIntro matrixStackRemaining matrixUnboundSeed (insert H) result xs left⟩
  let n := OrdinaryArithmetic.addTerm (suc d) excess
  have index : G B Γ matrixRetainedIndex n xs :=
    compositionValue addition ![.projection 1,matrixStackExcess] n xs ![suc d,excess]
      (additionValue (suc d) excess)
      (calls (.projection 1) matrixStackExcess (suc d) excess xs (projectionValue 1 xs) right)
  have valueType : G B Γ (stackField 0) ty xs :=
    onTape _ 2 ty xs (exact_OpenBoundRead (B := B) (Γ := Γ) ty i).2.1
  let term := consOf (literal 3 1) (consOf (stackField 0) (consOf matrixRetainedIndex (constantZero 3)))
  have slot := consOfGraph matrixRetainedIndex (constantZero 3) n z xs index (constantZeroValue xs)
  have payload :=
    consOfGraph (stackField 0) (consOf matrixRetainedIndex (constantZero 3)) ty (rawCons n z) xs valueType slot
  have termValue : G B Γ term (boundTerm ty n) xs :=
    consOfGraph (literal 3 1) (consOf (stackField 0) (consOf matrixRetainedIndex (constantZero 3)))
      (numeral 1) (rawCons ty (rawCons n z)) xs (literalGraph 1 xs) payload
  have know : G B Γ matrixUnboundSeed (suc (boundTerm ty n)) xs :=
    after .succ term _ (boundTerm ty n) xs (successorValue ![boundTerm ty n]) termValue
  exact (pastDepth H e d ty i result outside).trans
    (sel.trans (outputOf matrixUnboundSeed xs result _ know))

theorem exact_MatrixSlotHit : MatrixSlotHit := by
  intro H B α Γ e d ty i entryType arg tail excess raw result outside cursor addressed
  let xs := tape e (suc d) ty i
  let entry := rawCons entryType arg
  let remaining := rawCons entry tail
  have left : G B Γ matrixStackRemaining remaining xs := (fields e (suc d) ty i remaining excess cursor).1
  have sel : G B Γ (observe H) result xs ↔ G B Γ (insert H) result xs :=
    ⟨successorBranchElim matrixStackRemaining matrixUnboundSeed (insert H) result
      (pairTerm entry tail) xs left,
      successorBranchIntro matrixStackRemaining matrixUnboundSeed (insert H) result
        (pairTerm entry tail) xs left⟩
  obtain ⟨head⟩ := canonicalCell (body := B) (Γ := Γ) entry tail
  obtain ⟨data⟩ := canonicalCell (body := B) (Γ := Γ) entryType arg
  have item : G B Γ boundArgumentAddress arg ![remaining] :=
    makeUnary cellTail cellHead arg remaining entry
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight data)⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight head)⟩
  have read : G B Γ (applyUnary rawLeast boundArgumentAddress) raw ![remaining] :=
    makeUnary rawLeast boundArgumentAddress raw remaining arg addressed item
  have argValue : G B Γ matrixStackArg raw xs :=
    after (applyUnary rawLeast boundArgumentAddress) matrixStackRemaining raw remaining xs read left
  have routes := calls matrixStackArg (.projection 1) raw (suc d) xs argValue (projectionValue 1 xs)
  exact (pastDepth H e d ty i result outside).trans (sel.trans
    ⟨fun h => compositionRecover H ![matrixStackArg,.projection 1] result xs ![raw,suc d] h routes,
      fun h => compositionValue H ![matrixStackArg,.projection 1] result xs ![raw,suc d] h routes⟩)

#print axioms exact_MatrixSlotCursor
#print axioms exact_MatrixSlotLocal
#print axioms exact_MatrixSlotExhausted
#print axioms exact_MatrixSlotHit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2

