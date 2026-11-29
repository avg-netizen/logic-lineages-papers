module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationHeadsProofV1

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
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1 (cancellationBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildProofV1
  (exact_MatrixGapCancellationChild exact_MatrixGapCancellationParent)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1 (gapBoundsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1 (gapBounds)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConstructorsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem belowPacked (x : OTerm α) (fields : List (OTerm α)) (mem : x ∈ fields) :
    D B Γ (ltF x (packedBody fields)) := by
  induction fields with
  | nil => cases mem
  | cons head tail ih =>
    obtain ⟨left,right⟩ := exact_OpenRawConsBounds B α Γ head (packedBody tail)
    rcases List.mem_cons.mp mem with same | later
    · subst x
      exact left
    · exact strictTrans x (packedBody tail) (rawCons head (packedBody tail)) (ih later) right

theorem exact_CancellationFieldRank (tag : Nat) (x : OTerm α) (fields : List (OTerm α)) (mem : x ∈ fields) :
    D B Γ (ltF x (rawCons (numeral tag) (packedBody fields))) :=
  strictTrans x (packedBody fields) (rawCons (numeral tag) (packedBody fields))
    (belowPacked x fields mem) (exact_OpenRawConsBounds B α Γ (numeral tag) (packedBody fields)).2

theorem exact_MatrixGapCancellationOrdinary : MatrixGapCancellationOrdinary := by
  intro H B α Γ head args arg amount cutoff position raised expected raw earlier
  let A := gapBounds amount cutoff position ⊓
    (graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
      graph3 matrixShiftValue (suc expected) amount cutoff raw)
  let Δ := A :: Γ
  let goal := matrixColumnReport true (boundInstance H) arg
    position raised expected
  have reads : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have ranges : D B Δ (gapBounds amount cutoff position) := ⟨Derivation.conjunctionLeft reads⟩
  have hi : D B Δ (matrixColumnReport true matrixShiftBound (suc amount) cutoff raw raised) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reads)⟩
  have lo : D B Δ (matrixColumnReport true matrixShiftBound amount cutoff raw expected) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reads)⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixGapCancellationChild false H B α Δ raw args arg amount cutoff position goal
    (exact_CancellationFieldRank 4 args [head,args] (by simp)) (withHyp earlier A) ranges
  intro β j Θ h l keep high low combined
  let f := head.relabel j
  let qs := args.relabel j
  let a := arg.relabel j
  let n := amount.relabel j
  let c := cutoff.relabel j
  let posHere := position.relabel j
  let d := posHere
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,namedRename,sucRelabel] at big small
  have first := exact_MatrixProjectedOrdinary matrixShiftBound B β Θ (suc n) c f qs h high
  have second := exact_MatrixProjectedOrdinary matrixShiftBound B β Θ n c f qs l low
  have last := exact_MatrixProjectedOrdinary (boundInstance H) B β Θ a d f h l combined
  have complete := exact_MatrixGapCancellationParent true H B β Θ (namedTerm 4 f qs) a n c posHere
    (namedTerm 4 f h) (namedTerm 4 f l) (raised.relabel j) (expected.relabel j)
    first second last big small
  simpa only [goal,matrixColumnReportRename,addRelabel] using complete

theorem exact_MatrixGapCancellationNumbered : MatrixGapCancellationNumbered := by
  intro H B α Γ head ty ident left right arg amount cutoff position raised expected raw earlier
  let A := gapBounds amount cutoff position ⊓
    (graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
      graph3 matrixShiftValue (suc expected) amount cutoff raw)
  let Δ := A :: Γ
  let goal := matrixColumnReport true (boundInstance H) arg
    position raised expected
  have reads : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have ranges : D B Δ (gapBounds amount cutoff position) := ⟨Derivation.conjunctionLeft reads⟩
  have hi : D B Δ (matrixColumnReport true matrixShiftBound (suc amount) cutoff raw raised) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reads)⟩
  have lo : D B Δ (matrixColumnReport true matrixShiftBound amount cutoff raw expected) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reads)⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixGapCancellationChild false H B α Δ raw left arg amount cutoff position goal
    (exact_CancellationFieldRank 5 left [head,ty,ident,left,right] (by simp)) (withHyp earlier A) ranges
  intro β j Θ leftHi leftLo keep highLeft lowLeft mappedLeft
  let f := head.relabel j
  let s := ty.relabel j
  let id := ident.relabel j
  let l := left.relabel j
  let r := right.relabel j
  let a := arg.relabel j
  let n := amount.relabel j
  let c := cutoff.relabel j
  let posHere := position.relabel j
  let q := numberedTerm f s id l r
  have prec := renameInto (withHyp earlier A) j Θ keep
  simp only [cancellationBelowRawRename,raw,numberedRename] at prec
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,numberedRename,sucRelabel] at big small
  have rangesHere := renameInto ranges j Θ keep
  rw [gapBoundsRename] at rangesHere
  apply exact_MatrixGapCancellationChild false H B β Θ q r a n c posHere (goal.relabel j)
    (exact_CancellationFieldRank 5 r [f,s,id,l,r] (by simp)) prec rangesHere
  intro γ k Ω rightHi rightLo stay highRight lowRight mappedRight
  have lHi := renameInto highLeft k Ω stay
  have lLo := renameInto lowLeft k Ω stay
  have lRun := renameInto mappedLeft k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,addRelabel] at lHi lLo lRun
  have up := renameInto big k Ω stay
  have down := renameInto small k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,numberedRename] at up down
  let d := posHere.relabel k
  let q' := numberedTerm (f.relabel k) (s.relabel k) (id.relabel k) (l.relabel k) (r.relabel k)
  let live := numberedTerm (f.relabel k) (s.relabel k) (id.relabel k) (leftHi.relabel k) rightHi
  let result := numberedTerm (f.relabel k) (s.relabel k) (id.relabel k) (leftLo.relabel k) rightLo
  have first := exact_MatrixProjectedNumbered matrixShiftBound B γ Ω (suc (n.relabel k)) (c.relabel k)
    (f.relabel k) (s.relabel k) (id.relabel k) (l.relabel k) (r.relabel k)
    (leftHi.relabel k) rightHi lHi highRight
  have second := exact_MatrixProjectedNumbered matrixShiftBound B γ Ω (n.relabel k) (c.relabel k)
    (f.relabel k) (s.relabel k) (id.relabel k) (l.relabel k) (r.relabel k)
    (leftLo.relabel k) rightLo lLo lowRight
  have last := exact_MatrixProjectedNumbered (boundInstance H) B γ Ω (a.relabel k) d
    (f.relabel k) (s.relabel k) (id.relabel k) (leftHi.relabel k) rightHi
    (leftLo.relabel k) rightLo lRun mappedRight
  have complete := exact_MatrixGapCancellationParent true H B γ Ω q' (a.relabel k) (n.relabel k) (c.relabel k) (posHere.relabel k)
    live result ((raised.relabel j).relabel k) ((expected.relabel j).relabel k)
    first second last up down
  simpa only [goal,matrixColumnReportRename,addRelabel] using complete

#print axioms exact_CancellationFieldRank
#print axioms exact_MatrixGapCancellationOrdinary
#print axioms exact_MatrixGapCancellationNumbered

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationHeadsProofV1
