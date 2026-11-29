module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport headTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc addSucc congSuc)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans orderRight)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases withHyp weakStrictTrans)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak addStrictLeft)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess rejectOfGreater)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (predOne)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof (exact_OpenSingletonRetain)
open NumberedWindowInternalLiteralSingletonBoundMachineProof
  (boundInstance boundBeforeDepth boundAtDepth boundLowered shiftedInsertion)
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (readBoundComparison)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
  (exact_OpenBoundLoweredOfPredecessor exact_OpenPredOneSuccessor)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepBound (H : Program 2) (arg depth ty index : OTerm α)
    (before : D B Γ (ltF index depth)) :
    D B Γ (programGraph (boundInstance H) (suc (namedTerm 1 ty index))
      ![arg,depth,namedTerm 1 ty index]) := by
  let raw := namedTerm 1 ty index
  let xs : Fin 3 → OTerm α := ![arg,depth,raw]
  have early : D B Γ (programGraph boundBeforeDepth (suc z) xs) :=
    readBoundComparison ltTest arg depth ty index (suc z) (acceptOfLess index depth before)
  exact successorBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton (suc raw) z xs early (exact_OpenSingletonRetain arg depth raw)

private theorem lowerBound (H : Program 2) (arg depth ty index lowered : OTerm α)
    (past : D B Γ (ltF depth index)) (pred : D B Γ (unary predOne lowered index)) :
    D B Γ (programGraph (boundInstance H) (suc (namedTerm 1 ty lowered))
      ![arg,depth,namedTerm 1 ty index]) := by
  let xs : Fin 3 → OTerm α := ![arg,depth,namedTerm 1 ty index]
  let out := suc (namedTerm 1 ty lowered)
  have notEarly : D B Γ (programGraph boundBeforeDepth z xs) :=
    readBoundComparison ltTest arg depth ty index z (rejectOfGreater index depth past)
  have notHit : D B Γ (programGraph boundAtDepth z xs) :=
    readBoundComparison equalityTest arg depth ty index z (rejectBackwardOrder index depth past)
  have loweredAt := exact_OpenBoundLoweredOfPredecessor arg depth ty index lowered pred
  have chosen := zeroBranchIntro boundAtDepth boundLowered (shiftedInsertion H) out xs notHit loweredAt
  exact zeroBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton out xs notEarly chosen

private theorem moveThird (P : Program 3) (arg depth source target out : OTerm α)
    (same : D B Γ (eqn source target))
    (image : D B Γ (programGraph P out ![arg,depth,source])) :
    D B Γ (programGraph P out ![arg,depth,target]) := by
  unfold programGraph at image ⊢
  apply graphInputTransport B α 3 Γ _ out ![arg,depth,source] ![arg,depth,target] _ image
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl arg⟩
    (Fin.cases ⟨refl depth⟩ (Fin.cases same (fun j => Fin.elim0 j))) i

private theorem sameReports (H : Program 2) (arg amount cutoff position raw raised expected hi lo : OTerm α)
    (originalHi : D B Γ (programGraph matrixShiftValue (suc raised) ![suc amount,cutoff,raw]))
    (originalLo : D B Γ (programGraph matrixShiftValue (suc expected) ![amount,cutoff,raw]))
    (physicalHi : D B Γ (programGraph matrixShiftValue (suc hi) ![suc amount,cutoff,raw]))
    (physicalLo : D B Γ (programGraph matrixShiftValue (suc lo) ![amount,cutoff,raw]))
    (combined : D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc lo)
      ![arg,position,hi])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected)
      ![arg,position,raised]) := by
  let depth := position
  let P := singletonMatrixValue (boundInstance H)
  have same : D B Γ (eqn hi raised) :=
    (valueUnique matrixShiftValue (suc hi) (suc raised) ![suc amount,cutoff,raw]
      physicalHi originalHi).map cancelSuc
  have out : D B Γ (eqn (suc lo) (suc expected)) :=
    valueUnique matrixShiftValue (suc lo) (suc expected) ![amount,cutoff,raw] physicalLo originalLo
  exact outputTransport P (suc lo) (suc expected) ![arg,depth,raised] out
    (moveThird P arg depth hi raised (suc lo) same combined)

theorem exact_MatrixBoundGapCancellation : MatrixBoundGapCancellation := by
  intro H B α Γ arg amount cutoff position ty index raised expected raw lower upper originalHi originalLo
  let depth := position
  let comparison := ltF index cutoff
  apply formulaCases comparison _
  · have early : D B (comparison :: Γ) (ltF index cutoff) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have shiftUp := (exact_OpenMatrixShiftBound B α (comparison :: Γ) (suc amount) cutoff ty index).1 early
    have shiftDown := (exact_OpenMatrixShiftBound B α (comparison :: Γ) amount cutoff ty index).1 early
    have below : D B (comparison :: Γ) (ltF index depth) :=
      strictWeakTrans index cutoff depth early (withHyp lower comparison)
    exact sameReports H arg amount cutoff position raw raised expected raw raw
      (withHyp originalHi comparison) (withHyp originalLo comparison)
      (exact_MatrixValueAtBound matrixShiftBound B α (comparison :: Γ) (suc amount) cutoff ty index raw shiftUp)
      (exact_MatrixValueAtBound matrixShiftBound B α (comparison :: Γ) amount cutoff ty index raw shiftDown)
      (exact_MatrixValueAtBound (boundInstance H) B α (comparison :: Γ) arg depth ty index raw
        (keepBound H arg depth ty index below))
  · let Δ := comparison.not :: Γ
    let high := OrdinaryArithmetic.addTerm index (suc amount)
    let low := OrdinaryArithmetic.addTerm index amount
    have denied : D B Δ (ltF index cutoff).not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have weak : D B Δ (ltF cutoff (suc index)) := notLessWeak index cutoff denied
    have shiftUp := (exact_OpenMatrixShiftBound B α Δ (suc amount) cutoff ty index).2 weak
    have shiftDown := (exact_OpenMatrixShiftBound B α Δ amount cutoff ty index).2 weak
    obtain ⟨bounded⟩ := addStrictLeft amount cutoff (suc index) weak
    have bridge : Derivation B Δ (eqn (OrdinaryArithmetic.addTerm amount (suc index)) high) :=
      trans (addSucc amount index) (trans (congSuc (commutativity amount index)) (symm (addSucc index amount)))
    let limit := OrdinaryArithmetic.addTerm amount cutoff
    have gap : D B Δ (ltF limit high) := ⟨orderRight limit bridge bounded⟩
    have past : D B Δ (ltF depth high) :=
      weakStrictTrans position limit high (withHyp upper comparison.not) gap
    have pred : D B Δ (unary predOne low high) :=
      headTransport predOne low (suc low) high Fin.elim0
        ⟨symm (addSucc index amount)⟩ (exact_OpenPredOneSuccessor low)
    let hi := namedTerm 1 ty high
    let lo := namedTerm 1 ty low
    exact sameReports H arg amount cutoff position raw raised expected hi lo
      (withHyp originalHi comparison.not) (withHyp originalLo comparison.not)
      (exact_MatrixValueAtBound matrixShiftBound B α Δ (suc amount) cutoff ty index hi shiftUp)
      (exact_MatrixValueAtBound matrixShiftBound B α Δ amount cutoff ty index lo shiftDown)
      (exact_MatrixValueAtBound (boundInstance H) B α Δ arg depth ty high lo
        (lowerBound H arg depth ty high low past pred))

#print axioms exact_MatrixBoundGapCancellation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundProofV1
