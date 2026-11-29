module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2 (cancellationBelowRaw)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1 (cancellationBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildProofV1
  (exact_MatrixGapCancellationChild exact_MatrixGapCancellationParent)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1 (gapBoundsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1 (gapBounds)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConstructorsTargetsV1

attribute [local irreducible] programGraph

theorem exact_MatrixGapCancellationCons : MatrixGapCancellationCons := by
  intro H B α Γ head tail arg amount cutoff position raised expected raw earlier
  let P := matrixArgumentValue matrixShiftBound
  let A := gapBounds amount cutoff position ⊓
    (graph3 P raised (suc amount) cutoff raw ⊓ graph3 P expected amount cutoff raw)
  let Δ := A :: Γ
  let goal := matrixColumnReport false (boundInstance H) arg
    position raised expected
  have reads : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have ranges : D B Δ (gapBounds amount cutoff position) := ⟨Derivation.conjunctionLeft reads⟩
  have hi : D B Δ (matrixColumnReport false matrixShiftBound (suc amount) cutoff raw raised) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reads)⟩
  have lo : D B Δ (matrixColumnReport false matrixShiftBound amount cutoff raw expected) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reads)⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixGapCancellationChild true H B α Δ raw head arg amount cutoff position goal
    (exact_OpenRawConsBounds B α Δ head tail).1 (withHyp earlier A) ranges
  intro β j Θ hiHead loHead keep headHigh headLow headOut
  let h := head.relabel j
  let t := tail.relabel j
  let a := arg.relabel j
  let n := amount.relabel j
  let c := cutoff.relabel j
  let posHere := position.relabel j
  let r := rawCons h t
  have prec := renameInto (withHyp earlier A) j Θ keep
  simp only [cancellationBelowRawRename,raw,rawConsRename] at prec
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,rawConsRename,sucRelabel] at big small
  have rangesHere := renameInto ranges j Θ keep
  rw [gapBoundsRename] at rangesHere
  apply exact_MatrixGapCancellationChild false H B β Θ r t a n c posHere (goal.relabel j)
    (exact_OpenRawConsBounds B β Θ h t).2 prec rangesHere
  intro γ k Ω hiTail loTail stay tailHigh tailLow tailOut
  have hHi := renameInto headHigh k Ω stay
  have hLo := renameInto headLow k Ω stay
  have hRun := renameInto headOut k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,addRelabel] at hHi hLo hRun
  have up := renameInto big k Ω stay
  have down := renameInto small k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,rawConsRename] at up down
  let d := posHere.relabel k
  let raw' := rawCons (h.relabel k) (t.relabel k)
  let live := rawCons (hiHead.relabel k) hiTail
  let result := rawCons (loHead.relabel k) loTail
  have first := exact_MatrixProjectedCons matrixShiftBound B γ Ω (suc (n.relabel k)) (c.relabel k)
    (h.relabel k) (t.relabel k) (hiHead.relabel k) hiTail hHi tailHigh
  have second := exact_MatrixProjectedCons matrixShiftBound B γ Ω (n.relabel k) (c.relabel k)
    (h.relabel k) (t.relabel k) (loHead.relabel k) loTail hLo tailLow
  have last := exact_MatrixProjectedCons (boundInstance H) B γ Ω (a.relabel k) d
    (hiHead.relabel k) hiTail (loHead.relabel k) loTail hRun tailOut
  have complete := exact_MatrixGapCancellationParent false H B γ Ω raw' (a.relabel k) (n.relabel k) (c.relabel k) (posHere.relabel k)
    live result ((raised.relabel j).relabel k) ((expected.relabel j).relabel k)
    first second last up down
  simpa only [goal,matrixColumnReportRename,addRelabel] using complete

#print axioms exact_MatrixGapCancellationCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConsProofV1
