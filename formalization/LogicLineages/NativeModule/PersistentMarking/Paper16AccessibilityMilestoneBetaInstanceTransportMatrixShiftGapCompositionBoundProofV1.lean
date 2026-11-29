module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addZero congSuc)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename addRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases withHyp addWeakBoth)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans orderLeft orderRight)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open ID1Completion.InternalAdditionLawsProof (leftZero associativity)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1 (exact_MatrixRawConsCongruence)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1 (exact_MatrixInterchangeCompare)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1 (exact_InterchangeBoundIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def namedCongr (ty : OTerm α) {i j : OTerm α} (same : Derivation B Γ (eqn i j)) :
    Derivation B Γ (eqn (namedTerm 1 ty i) (namedTerm 1 ty j)) :=
  exact_MatrixRawConsCongruence (refl _) (exact_MatrixRawConsCongruence (refl ty)
    (exact_MatrixRawConsCongruence same (refl z)))

private theorem passKeep (amount base depth ty index : OTerm α)
    (early : D B Γ (ltF index (OrdinaryArithmetic.addTerm base depth))) :
    D B Γ (matrixPass true matrixShiftBound amount base depth (namedTerm 1 ty index) (namedTerm 1 ty index)) :=
  exact_MatrixValueAtBound matrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index _
    ((exact_OpenMatrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index).1 early)

private theorem passMove (amount base depth ty index : OTerm α)
    (weak : D B Γ (ltF (OrdinaryArithmetic.addTerm base depth) (suc index))) :
    D B Γ (matrixPass true matrixShiftBound amount base depth (namedTerm 1 ty index)
      (namedTerm 1 ty (OrdinaryArithmetic.addTerm index amount))) :=
  exact_MatrixValueAtBound matrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index _
    ((exact_OpenMatrixShiftBound B α Γ amount (OrdinaryArithmetic.addTerm base depth) ty index).2 weak)

private theorem zeroPass (base depth ty index : OTerm α) :
    D B Γ (matrixPass true matrixShiftBound z base depth (namedTerm 1 ty index) (namedTerm 1 ty index)) := by
  let cut := OrdinaryArithmetic.addTerm base depth
  let comparison := ltF index cut
  apply formulaCases comparison _
  · exact passKeep z base depth ty index ⟨Derivation.hypothesis List.mem_cons_self⟩
  · let Δ := comparison.not :: Γ
    have weak : D B Δ (ltF cut (suc index)) := notLessWeak index cut ⟨Derivation.hypothesis List.mem_cons_self⟩
    have moved := passMove z base depth ty index weak
    have same := namedCongr ty (addZero index (body := B) (Gamma := Δ))
    exact outputTransport (singletonMatrixValue matrixShiftBound) (suc (namedTerm 1 ty (OrdinaryArithmetic.addTerm index z)))
      (suc (namedTerm 1 ty index)) ![z,cut,namedTerm 1 ty index] ⟨congSuc same⟩ moved

private theorem boundAt (amount step gap depth ty index li lo ri ro : OTerm α)
    (bounded : D B Γ (ltF gap (suc amount))) :
    D B Γ (interchangeColumn true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
      (namedTerm 1 ty index) amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z depth li lo ri ro) := by
  let premise := (matrixPass true matrixShiftBound amount z depth (namedTerm 1 ty index) li ⊓
      matrixPass true matrixShiftBound step gap depth li lo) ⊓
    (matrixPass true matrixShiftBound z z depth (namedTerm 1 ty index) ri ⊓
      matrixPass true matrixShiftBound (OrdinaryArithmetic.addTerm amount step) z depth ri ro)
  let Δ := premise :: Γ
  have held : Derivation B Δ premise := Derivation.hypothesis List.mem_cons_self
  have actual : MatrixInterchangeReports true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
      B Δ (namedTerm 1 ty index) amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z depth li lo ri ro :=
    ⟨⟨Derivation.conjunctionLeft (Derivation.conjunctionLeft held)⟩,
     ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft held)⟩,
     ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight held)⟩,
     ⟨Derivation.conjunctionRight (Derivation.conjunctionRight held)⟩⟩
  let cut := OrdinaryArithmetic.addTerm z depth
  let compare := ltF index cut
  have result : D B Δ (eqn lo ro) := by
    apply formulaCases compare _
    · let Θ := compare :: Δ
      have early : D B Θ compare := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have below : D B Θ (ltF index depth) := early.map (orderRight index (leftZero depth))
      have belowGap := strictWeakTrans index depth (OrdinaryArithmetic.addTerm gap depth) below
        (rightWeakAdd gap depth)
      have computed : MatrixInterchangeReports true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
          B Θ (namedTerm 1 ty index) amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z depth
          (namedTerm 1 ty index) (namedTerm 1 ty index) (namedTerm 1 ty index) (namedTerm 1 ty index) :=
        ⟨passKeep amount z depth ty index early,passKeep step gap depth ty index belowGap,
          zeroPass z depth ty index,passKeep (OrdinaryArithmetic.addTerm amount step) z depth ty index early⟩
      exact exact_MatrixInterchangeCompare true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
        B α Θ (namedTerm 1 ty index) amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z depth li lo ri ro
        _ _ _ _ ⟨withHyp actual.leftInner compare,withHyp actual.leftOuter compare,
          withHyp actual.rightInner compare,withHyp actual.rightOuter compare⟩ computed ⟨refl _⟩
    · let Θ := compare.not :: Δ
      have weak : D B Θ (ltF cut (suc index)) := notLessWeak index cut ⟨Derivation.hypothesis List.mem_cons_self⟩
      have depthBelow : D B Θ (ltF depth (suc index)) := weak.map (orderLeft (suc index) (leftZero depth))
      have gapBound := addWeakBoth gap amount depth index (withHyp (withHyp bounded premise) compare.not) depthBelow
      have later : D B Θ (ltF (OrdinaryArithmetic.addTerm gap depth) (suc (OrdinaryArithmetic.addTerm index amount))) :=
        gapBound.map (orderRight _ (congSuc (commutativity amount index)))
      let hi := namedTerm 1 ty (OrdinaryArithmetic.addTerm index amount)
      let lhs := namedTerm 1 ty (OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm index amount) step)
      let rhs := namedTerm 1 ty (OrdinaryArithmetic.addTerm index (OrdinaryArithmetic.addTerm amount step))
      have computed : MatrixInterchangeReports true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
          B Θ (namedTerm 1 ty index) amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z depth
          hi lhs (namedTerm 1 ty index) rhs :=
        ⟨passMove amount z depth ty index weak,passMove step gap depth ty (OrdinaryArithmetic.addTerm index amount) later,
          zeroPass z depth ty index,passMove (OrdinaryArithmetic.addTerm amount step) z depth ty index weak⟩
      exact exact_MatrixInterchangeCompare true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
        B α Θ (namedTerm 1 ty index) amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z depth li lo ri ro
        hi lhs (namedTerm 1 ty index) rhs ⟨withHyp actual.leftInner compare.not,withHyp actual.leftOuter compare.not,
          withHyp actual.rightInner compare.not,withHyp actual.rightOuter compare.not⟩ computed
        ⟨namedCongr ty (associativity index amount step)⟩
  exact result.map Derivation.implicationIntroduction

theorem exact_OpenMatrixShiftGapCompositionBound : OpenMatrixShiftGapCompositionBound := by
  intro B α Γ amount step gap bounded
  apply exact_InterchangeBoundIntro matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
    amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z
  intro β j Δ v keep
  have boundJ := renameInto bounded j Δ keep
  simp only [orderRename,sucRelabel] at boundJ
  have shape : NumberedWindowInternalLiteralSingletonBoundOpenRowsProof.boundTerm (v 0) (v 1) = namedTerm 1 (v 0) (v 1) := rfl
  rw [shape]
  simpa only [zRelabel,addRelabel] using boundAt (amount.relabel j) (step.relabel j) (gap.relabel j)
    (v 2) (v 0) (v 1) (v 3) (v 4) (v 5) (v 6) boundJ

#print axioms exact_OpenMatrixShiftGapCompositionBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundProofV1
