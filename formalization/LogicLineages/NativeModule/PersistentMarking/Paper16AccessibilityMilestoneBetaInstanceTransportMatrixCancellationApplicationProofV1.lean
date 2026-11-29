module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationApplicationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftBound)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2 (cancellationBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixCancellationChild exact_MatrixCancellationParent matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationConstructorsTargetsV1

attribute [local irreducible] programGraph

theorem exact_MatrixCancellationApplication : MatrixCancellationApplication := by
  intro H B α Γ dom cod fn param arg amount cutoff raised expected raw earlier
  let A := graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
    graph3 matrixShiftValue (suc expected) amount cutoff raw
  let Δ := A :: Γ
  let goal := matrixColumnReport true (boundInstance H) arg
    (OrdinaryArithmetic.addTerm amount cutoff) raised expected
  have reads : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have hi : D B Δ (matrixColumnReport true matrixShiftBound (suc amount) cutoff raw raised) :=
    ⟨Derivation.conjunctionLeft reads⟩
  have lo : D B Δ (matrixColumnReport true matrixShiftBound amount cutoff raw expected) :=
    ⟨Derivation.conjunctionRight reads⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixCancellationChild true H B α Δ raw fn arg amount cutoff goal
    (exact_CancellationFieldRank 6 fn [dom,cod,fn,param] (by simp)) (withHyp earlier A)
  intro β j Θ leftHi leftLo keep highLeft lowLeft mappedLeft
  let b := dom.relabel j
  let s := cod.relabel j
  let l := fn.relabel j
  let r := param.relabel j
  let a := arg.relabel j
  let n := amount.relabel j
  let c := cutoff.relabel j
  let q := auxiliaryTerm b s l r
  have prec := renameInto (withHyp earlier A) j Θ keep
  simp only [cancellationBelowRawRename,raw,auxiliaryRename] at prec
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,auxiliaryRename,sucRelabel] at big small
  apply exact_MatrixCancellationChild true H B β Θ q r a n c (goal.relabel j)
    (exact_CancellationFieldRank 6 r [b,s,l,r] (by simp)) prec
  intro γ k Ω rightHi rightLo stay highRight lowRight mappedRight
  have lHi := renameInto highLeft k Ω stay
  have lLo := renameInto lowLeft k Ω stay
  have lRun := renameInto mappedLeft k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,addRelabel] at lHi lLo lRun
  have up := renameInto big k Ω stay
  have down := renameInto small k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,auxiliaryRename] at up down
  let d := OrdinaryArithmetic.addTerm (n.relabel k) (c.relabel k)
  let q' := auxiliaryTerm (b.relabel k) (s.relabel k) (l.relabel k) (r.relabel k)
  let live := auxiliaryTerm (b.relabel k) (s.relabel k) (leftHi.relabel k) rightHi
  let result := auxiliaryTerm (b.relabel k) (s.relabel k) (leftLo.relabel k) rightLo
  have first := exact_MatrixProjectedApplication matrixShiftBound B γ Ω (suc (n.relabel k)) (c.relabel k)
    (b.relabel k) (s.relabel k) (l.relabel k) (r.relabel k)
    (leftHi.relabel k) rightHi lHi highRight
  have second := exact_MatrixProjectedApplication matrixShiftBound B γ Ω (n.relabel k) (c.relabel k)
    (b.relabel k) (s.relabel k) (l.relabel k) (r.relabel k)
    (leftLo.relabel k) rightLo lLo lowRight
  have last := exact_MatrixProjectedApplication (boundInstance H) B γ Ω (a.relabel k) d
    (b.relabel k) (s.relabel k) (leftHi.relabel k) rightHi
    (leftLo.relabel k) rightLo lRun mappedRight
  have complete := exact_MatrixCancellationParent true H B γ Ω q' (a.relabel k) (n.relabel k) (c.relabel k)
    live result ((raised.relabel j).relabel k) ((expected.relabel j).relabel k)
    first second last up down
  simpa only [goal,matrixColumnReportRename,addRelabel] using complete

#print axioms exact_MatrixCancellationApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationApplicationProofV1
