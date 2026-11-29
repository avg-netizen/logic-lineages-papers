module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenHitProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Bound cursor selection agrees before and at the new binder.
Frozen target SHA-256 `9da35f21dd37da1e73e36a7609f93bedd07702d088bd57afee3d37fde52af7a0`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess rejectOfEqual)
open ID1Completion.InternalNumericIteration (repeatProgram)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIntroduction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans addSucc addZero congSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof (exact_OpenSingletonRetain)
open NumberedWindowInternalLiteralSingletonBoundMachineProof
  (boundShape boundInstance boundBeforeDepth boundAtDepth boundLowered shiftedInsertion directInsertion)
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (readBoundComparison)
open NumberedWindowInternalLiteralSingletonBoundOpenHitProof (exact_OpenShiftedInsertionPositive)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2 (exact_StackMatrixBoundAtZero)
open Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1 (exact_MatrixPushCursorNewest)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2 (exact_MatrixSlotLocal exact_MatrixSlotHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem belowSuccessor (i : OTerm α) : Nonempty (Derivation B Γ (ltF i (suc i))) := by
  apply actualOriginalOrderIntroduction B α Γ i (suc i) z
  rw [onEquality]
  exact ⟨trans (addSucc i z) (congSuc (addZero i))⟩

private theorem singletonKeep (H : Program 2) (arg depth t i : OTerm α)
    (lt : Nonempty (Derivation B Γ (ltF i depth))) :
    G B Γ (boundInstance H) (suc (boundTerm t i)) ![arg,depth,boundTerm t i] := by
  let raw := boundTerm t i
  let xs : Fin 3 → OTerm α := ![arg,depth,raw]
  have flag := readBoundComparison ltTest arg depth t i (suc z) (acceptOfLess i depth lt)
  exact successorBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton (suc raw) z xs flag (exact_OpenSingletonRetain arg depth raw)

private theorem singletonHit (H : Program 2) (arg depth t out : OTerm α)
    (hit : G B Γ (shiftedInsertion H) out ![arg,depth,boundTerm t depth]) :
    G B Γ (boundInstance H) out ![arg,depth,boundTerm t depth] := by
  let xs : Fin 3 → OTerm α := ![arg,depth,boundTerm t depth]
  have early : G B Γ boundBeforeDepth z xs :=
    readBoundComparison ltTest arg depth t depth z (rejectOfEqual depth depth ⟨refl _⟩)
  have same : G B Γ boundAtDepth (suc z) xs :=
    readBoundComparison equalityTest arg depth t depth (suc z) (equalityOfEqual depth depth ⟨refl _⟩)
  have picked := successorBranchIntro boundAtDepth boundLowered (shiftedInsertion H) out z xs same hit
  exact zeroBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton out xs early picked

private theorem noShift (H : Program 2) (arg raw : OTerm α) :
    G B Γ (shiftedInsertion H) (suc arg) ![arg,z,raw] := by
  let xs : Fin 3 → OTerm α := ![arg,z,raw]
  have direct : G B Γ directInsertion (suc arg) xs := by
    apply compositionValue .succ (fun _ : Fin 1 => .projection 0) (suc arg) xs ![arg]
      (successorValue ![arg])
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  exact zeroBranchIntro (.projection 1) directInsertion
    (.composition H ![.projection 0,.projection 1]) (suc arg) xs (projectionValue 1 xs) direct

private theorem readInput (p : Program 1) (i : Fin 2) (out : OTerm α)
    (xs : Fin 2 → OTerm α) (given : Nonempty (Derivation B Γ (unary p out (xs i)))) :
    G B Γ (seedInput p i) out xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] given
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem newestCursor (seed : Program 2) (old ty t addr arg : OTerm α)
    (report : Nonempty (Derivation B Γ (unary rawLeast arg addr))) :
    G B Γ (cursorSeed seed) arg ![rawCons (rawCons ty addr) old,boundTerm t z] := by
  let entry := rawCons ty addr
  let entries := rawCons entry old
  let state := rawCons entries z
  let raw := boundTerm t z
  let xs : Fin 2 → OTerm α := ![entries,raw]
  let ys : Fin 2 → OTerm α := ![state,t]
  obtain ⟨row⟩ := canonicalCell (body := B) (Γ := Γ) entries z
  obtain ⟨cons⟩ := canonicalCell (body := B) (Γ := Γ) entry old
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) ty addr
  have current : Nonempty (Derivation B Γ (unary cellHead entries state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight row)⟩
  have address : Nonempty (Derivation B Γ (unary boundArgumentAddress addr entries)) :=
    makeUnary cellTail cellHead addr entries entry
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight pair)⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cons)⟩
  have read := makeUnary rawLeast boundArgumentAddress arg entries addr report address
  have inserted := makeUnary (applyUnary rawLeast boundArgumentAddress) cellHead arg state entries read current
  have found : G B Γ emitBoundCursor arg ys :=
    successorBranchIntro (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm arg _ ys
      (readInput cellHead 0 entries ys current) (readInput _ 0 arg ys inserted)
  obtain ⟨onBound,onType,onIndex⟩ := exact_OpenBoundRead (B := B) (Γ := Γ) t z
  have cursor : G B Γ stackCursor state xs := by
    apply compositionValue (repeatProgram cursorStep) ![seedInput (field 1) 1,cursorInitial]
      state xs ![z,state] (repeatZeroValue cursorStep state)
    intro i
    exact Fin.cases (readInput (field 1) 1 z xs onIndex)
      (Fin.cases (consOfGraph (.projection 0) (constantZero 2) entries z xs
        (projectionValue 0 xs) (constantZeroValue xs)) (fun j => Fin.elim0 j)) i
  have picked : G B Γ cursorBoundSeed arg xs := by
    apply compositionValue emitBoundCursor ![stackCursor,seedInput (field 0) 1] arg xs ys found
    intro i
    exact Fin.cases cursor (Fin.cases (readInput (field 0) 1 t xs onType) (fun j => Fin.elim0 j)) i
  exact successorBranchIntro (seedInput boundShape 1) seed cursorBoundSeed arg z xs
    (readInput boundShape 1 (suc z) xs onBound) picked

theorem exact_MatrixFusionAtLocalBound : MatrixFusionAtLocalBound := by
  intro H B α Γ old entry arg depth ty index early
  let raw := boundTerm ty index
  have before := rightSuccessor index (suc depth) early
  have oldRun := (exact_MatrixSlotLocal H B α Γ old (suc depth) ty index (suc raw) before).mpr ⟨refl _⟩
  have newRun := (exact_MatrixSlotLocal H B α Γ (rawCons entry old) depth ty index (suc raw) early).mpr ⟨refl _⟩
  exact ⟨exact_MatrixValueAtBound (stackMatrixBound H) B α Γ old (suc (suc depth)) ty index raw oldRun,
    exact_MatrixValueAtBound (stackMatrixBound H) B α Γ (rawCons entry old) (suc depth) ty index raw newRun,
    exact_MatrixValueAtBound (boundInstance H) B α Γ arg (suc depth) ty index raw
      (singletonKeep H arg (suc depth) ty index early)⟩

theorem exact_MatrixFusionAtNewestZero : MatrixFusionAtNewestZero := by
  intro H B α Γ old entryTy addr arg ty report
  let raw := boundTerm ty z
  let seed : Program 2 := .projection 1
  let entries := rawCons (rawCons entryTy addr) old
  have early : Nonempty (Derivation B Γ (ltF z (suc z))) := belowSuccessor z
  have prior := (exact_MatrixSlotLocal H B α Γ old z ty z (suc raw) early).mpr ⟨refl _⟩
  have cursor := newestCursor seed old entryTy ty addr arg report
  have next := (exact_StackMatrixBoundAtZero H seed B α Γ entries ty z arg).mpr cursor
  have inserted : G B Γ (boundInstance H) (suc arg) ![arg,z,raw] :=
    singletonHit H arg z ty (suc arg) (noShift H arg raw)
  exact ⟨exact_MatrixValueAtBound (stackMatrixBound H) B α Γ old (suc z) ty z raw prior,
    exact_MatrixValueAtBound (stackMatrixBound H) B α Γ entries z ty z arg next,
    exact_MatrixValueAtBound (boundInstance H) B α Γ arg z ty z arg inserted⟩

theorem exact_MatrixFusionAtNewestPositive : MatrixFusionAtNewestPositive := by
  intro H B α Γ old entryTy addr arg depth ty image report shifted
  let n := suc depth
  let raw := boundTerm ty n
  let entries := rawCons (rawCons entryTy addr) old
  let state := rawCons entries z
  have early : Nonempty (Derivation B Γ (ltF n (suc n))) := belowSuccessor n
  have prior := (exact_MatrixSlotLocal H B α Γ old n ty n (suc raw) early).mpr ⟨refl _⟩
  have cursor := (exact_MatrixPushCursorNewest B α Γ entries n ty state).mpr ⟨refl _⟩
  have test := rejectOfEqual (body := B) (Gamma := Γ) n n ⟨refl n⟩
  have next := (exact_MatrixSlotHit H B α Γ entries depth ty n entryTy addr old z arg
    (suc image) test cursor report).mpr shifted
  have inserted := singletonHit H arg n ty (suc image)
    (exact_OpenShiftedInsertionPositive H arg depth raw (suc image) shifted)
  exact ⟨exact_MatrixValueAtBound (stackMatrixBound H) B α Γ old (suc n) ty n raw prior,
    exact_MatrixValueAtBound (stackMatrixBound H) B α Γ entries n ty n image next,
    exact_MatrixValueAtBound (boundInstance H) B α Γ arg n ty n image inserted⟩

#print axioms exact_MatrixFusionAtLocalBound
#print axioms exact_MatrixFusionAtNewestZero
#print axioms exact_MatrixFusionAtNewestPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestProofV1
