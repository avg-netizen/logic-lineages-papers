module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSuccessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawArgsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellTargets (certifiedCell)
open NumberedWindowInternalSparseFieldCellCasesProof (cellBinary)
open NumberedWindowInternalSparseFieldCellSuccessProof (cellToCons)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1 (cancellationBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRetapeProofV1
  (exact_MatrixGapCancellationRetape cancellationArgsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1 (exact_MatrixGapCancellationRejectedArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConsProofV1 (exact_MatrixGapCancellationCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem acceptedCell (H : Program 2) (raw arg amount cutoff position raised expected : OTerm α)
    (earlier : D B Γ (cancellationBelowRaw H raw))
    (accepted : D B Γ (unary cellGood (suc z) raw)) :
    D B Γ (cancellationArgs H raw arg amount cutoff position raised expected) := by
  let goal := cancellationArgs H raw arg amount cutoff position raised expected
  apply programCases cellHead ![raw] goal
  intro β j Δ head keep front
  simp only [inputsRename] at front
  let q := raw.relabel j
  have positive := renameInto accepted j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at positive
  have prec := renameInto earlier j Δ keep
  simp only [cancellationBelowRawRename] at prec
  apply programCases cellTail ![q] (goal.relabel j)
  intro γ k Θ tail stay back
  simp only [inputsRename] at back
  have live := renameInto positive k Θ stay
  simp only [unaryRename,sucRelabel,zRelabel] at live
  have h := renameInto front k Θ stay
  simp only [programRename,inputsRename] at h
  have prior := renameInto prec k Θ stay
  simp only [cancellationBelowRawRename] at prior
  let raw' := q.relabel k
  let hd := head.relabel k
  let a := (arg.relabel j).relabel k
  let m := (amount.relabel j).relabel k
  let c := (cutoff.relabel j).relabel k
  let posHere := (position.relabel j).relabel k
  let u := (raised.relabel j).relabel k
  let v := (expected.relabel j).relabel k
  obtain ⟨x⟩ := live
  obtain ⟨y⟩ := h
  obtain ⟨w⟩ := back
  have cell : D B Θ (certifiedCell raw' hd tail) :=
    ⟨Derivation.conjunctionIntroduction x (Derivation.conjunctionIntroduction y w)⟩
  have same := consEquation raw' hd tail (cellToCons raw' hd tail cell)
  have moved := exact_MatrixGapCancellationRetape H B γ Θ raw' (rawCons hd tail) a m c posHere u v same
  have result := moved.2.2 (exact_MatrixGapCancellationCons H B γ Θ hd tail a m c posHere u v (moved.1 prior))
  simpa only [goal,cancellationArgsRename] using result

theorem exact_MatrixGapCancellationArbitraryArgs : MatrixGapCancellationArbitraryArgs := by
  intro H B α Γ raw arg amount cutoff position raised expected earlier
  let rejected := unary cellGood z raw
  let live := unary cellGood (suc z) raw
  obtain ⟨choice⟩ := cellBinary (body := B) (Γ := Γ) raw
  obtain ⟨no⟩ := exact_MatrixGapCancellationRejectedArgs H B α (rejected :: Γ)
    raw arg amount cutoff position raised expected ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨yes⟩ := acceptedCell H raw arg amount cutoff position raised expected
    (withHyp earlier live) ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨disjunctionElimination choice (Derivation.implicationIntroduction no)
    (Derivation.implicationIntroduction yes)⟩

#print axioms exact_MatrixGapCancellationArbitraryArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawArgsProofV1
