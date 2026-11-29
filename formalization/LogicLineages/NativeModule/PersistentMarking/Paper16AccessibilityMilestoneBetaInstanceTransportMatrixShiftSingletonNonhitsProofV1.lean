module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addSucc)
open ID1Completion.InternalAdditionLawsProof (leftZero leftSuccessor associativity congAddLeft)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel orderRename)
open ID1Completion.InternalOriginalOrderProof (orderCases congAddRight)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases withHyp addStrictRight weakStrictTrans)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans orderLeft orderRight rightSuccessor)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
  (exact_MatrixInterchangeCompare matrixInterchangeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def reorder (offset step depth : OTerm α) :
    Derivation B Γ (eqn (OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset depth) step)
      (OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset step) depth)) :=
  trans (associativity offset depth step)
    (trans (congAddLeft offset (commutativity depth step)) (symm (associativity offset step depth)))

private theorem shiftKeep (amount base depth ty index : OTerm α)
    (early : D B Γ (ltF index (OrdinaryArithmetic.addTerm base depth))) :
    D B Γ (matrixPass true matrixShiftBound amount base depth (namedTerm 1 ty index) (namedTerm 1 ty index)) :=
  exact_MatrixValueAtBound matrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index _
    ((exact_OpenMatrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index).1 early)

private theorem shiftMove (amount base depth ty index : OTerm α)
    (weak : D B Γ (ltF (OrdinaryArithmetic.addTerm base depth) (suc index))) :
    D B Γ (matrixPass true matrixShiftBound amount base depth (namedTerm 1 ty index)
      (namedTerm 1 ty (OrdinaryArithmetic.addTerm index amount))) :=
  exact_MatrixValueAtBound matrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index _
    ((exact_OpenMatrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index).2 weak)

private theorem singleKeep (H : Program 2) (arg base depth ty index : OTerm α)
    (early : D B Γ (ltF index (OrdinaryArithmetic.addTerm base depth))) :
    D B Γ (matrixPass true (boundInstance H) arg base depth (namedTerm 1 ty index) (namedTerm 1 ty index)) :=
  exact_MatrixValueAtBound (boundInstance H) B α Γ arg (OrdinaryArithmetic.addTerm base depth) ty index _
    ((exact_OpenLexicalSingletonRuns H B α Γ arg (OrdinaryArithmetic.addTerm base depth) ty index).1 early)

private theorem singleLower (H : Program 2) (arg base depth ty index previous : OTerm α)
    (past : D B Γ (ltF (OrdinaryArithmetic.addTerm base depth) index)) (pred : D B Γ (eqn index (suc previous))) :
    D B Γ (matrixPass true (boundInstance H) arg base depth (namedTerm 1 ty index) (namedTerm 1 ty previous)) :=
  exact_MatrixValueAtBound (boundInstance H) B α Γ arg (OrdinaryArithmetic.addTerm base depth) ty index _
    ((exact_OpenLexicalSingletonRuns H B α Γ arg (OrdinaryArithmetic.addTerm base depth) ty index).2.1 previous past pred)

private theorem before (H : Program 2) (arg offset step depth ty index li lo ri ro : OTerm α)
    (actual : ShiftSingletonRuns H B Γ arg offset step depth ty index li lo ri ro)
    (prior : D B Γ (ltF index (OrdinaryArithmetic.addTerm offset depth))) : D B Γ (eqn lo ro) := by
  let cut := OrdinaryArithmetic.addTerm z depth
  let low := OrdinaryArithmetic.addTerm offset depth
  let high := OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset step) depth
  let raw := namedTerm 1 ty index
  let compare := ltF index cut
  apply formulaCases compare _
  · let Δ := compare :: Γ
    have early : D B Δ (ltF index cut) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have belowDepth := early.map (orderRight index (leftZero depth))
    have belowHigh := strictWeakTrans index depth high belowDepth (rightWeakAdd (OrdinaryArithmetic.addTerm offset step) depth)
    exact exact_MatrixInterchangeCompare true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
      B α Δ raw step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z depth li lo ri ro raw raw raw raw
      ⟨withHyp actual.leftInner compare,withHyp actual.leftOuter compare,
        withHyp actual.rightInner compare,withHyp actual.rightOuter compare⟩
      ⟨shiftKeep step z depth ty index early,singleKeep H arg (OrdinaryArithmetic.addTerm offset step) depth ty index belowHigh,
        singleKeep H arg offset depth ty index (withHyp prior compare),shiftKeep step z depth ty index early⟩ ⟨refl raw⟩
  · let Δ := compare.not :: Γ
    let moved := namedTerm 1 ty (OrdinaryArithmetic.addTerm index step)
    have weak : D B Δ (ltF cut (suc index)) := notLessWeak index cut ⟨Derivation.hypothesis List.mem_cons_self⟩
    have shiftedLess := addStrictRight index low step (withHyp prior compare.not)
    have belowHigh := shiftedLess.map (orderRight _ (reorder offset step depth))
    exact exact_MatrixInterchangeCompare true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
      B α Δ raw step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z depth li lo ri ro moved moved raw moved
      ⟨withHyp actual.leftInner compare.not,withHyp actual.leftOuter compare.not,
        withHyp actual.rightInner compare.not,withHyp actual.rightOuter compare.not⟩
      ⟨shiftMove step z depth ty index weak,
        singleKeep H arg (OrdinaryArithmetic.addTerm offset step) depth ty (OrdinaryArithmetic.addTerm index step) belowHigh,
        singleKeep H arg offset depth ty index (withHyp prior compare.not),shiftMove step z depth ty index weak⟩ ⟨refl moved⟩

private theorem after (H : Program 2) (arg offset step depth ty index li lo ri ro : OTerm α)
    (actual : ShiftSingletonRuns H B Γ arg offset step depth ty index li lo ri ro)
    (past : D B Γ (ltF (OrdinaryArithmetic.addTerm offset depth) index)) : D B Γ (eqn lo ro) := by
  let low := OrdinaryArithmetic.addTerm offset depth
  let goal := eqn lo ro
  apply orderCases Γ low index goal past
  intro β j Δ gap keep same
  let d := depth.relabel j
  let o := offset.relabel j
  let t := step.relabel j
  let i := index.relabel j
  let a := arg.relabel j
  let tau := ty.relabel j
  let l := OrdinaryArithmetic.addTerm o d
  let h := OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm o t) d
  let p := OrdinaryArithmetic.addTerm l gap
  let cut := OrdinaryArithmetic.addTerm z d
  have original := matrixInterchangeReportsRename true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
    (namedTerm 1 ty index) step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z depth li lo ri ro j keep actual
  simp only [namedRename,addRelabel,zRelabel] at original
  have pastJ := renameInto past j Δ keep
  simp only [orderRename,addRelabel] at pastJ
  simp only [low,addRelabel] at same
  have sameJ : D B Δ (eqn i (suc p)) := same.map (fun e => trans (symm e) (addSucc l gap))
  have predBound : D B Δ (ltF d (suc p)) := weakTrans d l p (rightWeakAdd o d) (leftWeakAdd l gap)
  have predAbove : D B Δ (ltF cut (suc p)) := predBound.map (orderLeft (suc p) (symm (leftZero d)))
  have iBound := rightSuccessor cut i (weakStrictTrans cut l i
    ((rightWeakAdd o d).map (orderLeft (suc l) (symm (leftZero d)))) pastJ)
  have greater := (addStrictRight l i t pastJ).map (orderLeft (OrdinaryArithmetic.addTerm i t) (reorder o t d))
  have movedPred : D B Δ (eqn (OrdinaryArithmetic.addTerm i t) (suc (OrdinaryArithmetic.addTerm p t))) :=
    sameJ.map (fun e => trans (congAddRight t e) (leftSuccessor p t))
  let shifted := namedTerm 1 tau (OrdinaryArithmetic.addTerm i t)
  let lowered := namedTerm 1 tau p
  let result := namedTerm 1 tau (OrdinaryArithmetic.addTerm p t)
  have checked := exact_MatrixInterchangeCompare true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
    B β Δ (namedTerm 1 tau i) t a a t z (OrdinaryArithmetic.addTerm o t) o z d
    (li.relabel j) (lo.relabel j) (ri.relabel j) (ro.relabel j) shifted result lowered result original
    ⟨shiftMove t z d tau i iBound,singleLower H a (OrdinaryArithmetic.addTerm o t) d tau (OrdinaryArithmetic.addTerm i t)
      (OrdinaryArithmetic.addTerm p t) greater movedPred,singleLower H a o d tau i p pastJ sameJ,
      shiftMove t z d tau p predAbove⟩ ⟨refl result⟩
  simpa only [goal,eqnRelabel] using checked

theorem exact_OpenMatrixShiftSingletonNonhits : OpenMatrixShiftSingletonNonhits := by
  intro H B α Γ arg offset step depth ty index li lo ri ro actual
  exact ⟨before H arg offset step depth ty index li lo ri ro actual,
    after H arg offset step depth ty index li lo ri ro actual⟩

#print axioms exact_OpenMatrixShiftSingletonNonhits

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsProofV1
