module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelope (nodeGood applyUnary exactBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1 (cancellationTerm cancellationArgs gapBounds)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildProofV1 (exact_MatrixGapCancellationParent)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1 (MatrixNoTermHeader)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
  (exact_MatrixTermZeroRoute exact_MatrixArgsZeroRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem alignTerm (H : Program 2) (raw arg amount cutoff position hi lo raised expected : OTerm α)
    (h : D B Γ (programGraph matrixShiftValue (suc hi) ![suc amount,cutoff,raw]))
    (l : D B Γ (programGraph matrixShiftValue (suc lo) ![amount,cutoff,raw]))
    (combined : D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc lo)
      ![arg,position,hi])) :
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected) := by
  let A := gapBounds amount cutoff position ⊓
    (graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
      graph3 matrixShiftValue (suc expected) amount cutoff raw)
  have reports : Derivation B (A :: Γ) A := Derivation.hypothesis List.mem_cons_self
  have result := exact_MatrixGapCancellationParent true H B α (A :: Γ) raw arg amount cutoff position
    hi lo raised expected (withHyp h A) (withHyp l A) (withHyp combined A)
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reports)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reports)⟩
  exact result.map Derivation.implicationIntroduction

theorem exact_MatrixGapCancellationAtoms : MatrixGapCancellationAtoms := by
  intro H B α Γ ty arg amount cutoff position raised expected
  let depth := position
  constructor
  · intro name
    let raw := namedTerm 0 ty name
    exact alignTerm H raw arg amount cutoff position raw raw raised expected
      ((exact_MatrixRetainedAtoms matrixShiftBound B α Γ (suc amount) cutoff ty).1 name)
      ((exact_MatrixRetainedAtoms matrixShiftBound B α Γ amount cutoff ty).1 name)
      ((exact_MatrixRetainedAtoms (boundInstance H) B α Γ arg depth ty).1 name)
  · let raw := rawCons (numeral 3) (rawCons ty z)
    exact alignTerm H raw arg amount cutoff position raw raw raised expected
      (exact_MatrixRetainedAtoms matrixShiftBound B α Γ (suc amount) cutoff ty).2
      (exact_MatrixRetainedAtoms matrixShiftBound B α Γ amount cutoff ty).2
      (exact_MatrixRetainedAtoms (boundInstance H) B α Γ arg depth ty).2

private theorem noHeaderAtZero (bound : Program 3) : MatrixNoTermHeader bound B Γ (z : OTerm α) := by
  intro tag arity atTag _
  let Y := conjunction (.composition equalityTest ![cellHead,literal 1 tag]) (applyUnary (exactBody arity) cellTail)
  exact rejectLeft cellGood Y ![z] nilReject

theorem exact_MatrixGapCancellationRejectedTerm : MatrixGapCancellationRejectedTerm := by
  intro H B α Γ raw arg amount cutoff position raised expected allRejected
  let depth := position
  exact alignTerm H raw arg amount cutoff position z z raised expected
    (exact_MatrixTermZeroRoute matrixShiftBound B α Γ (suc amount) cutoff raw (allRejected matrixShiftBound))
    (exact_MatrixTermZeroRoute matrixShiftBound B α Γ amount cutoff raw (allRejected matrixShiftBound))
    (exact_MatrixTermZeroRoute (boundInstance H) B α Γ arg depth z (noHeaderAtZero (boundInstance H)))

theorem exact_MatrixGapCancellationRejectedArgs : MatrixGapCancellationRejectedArgs := by
  intro H B α Γ raw arg amount cutoff position raised expected rejected
  let depth := position
  let P := matrixArgumentValue matrixShiftBound
  let A := gapBounds amount cutoff position ⊓
    (graph3 P raised (suc amount) cutoff raw ⊓ graph3 P expected amount cutoff raw)
  have reports : Derivation B (A :: Γ) A := Derivation.hypothesis List.mem_cons_self
  have h := exact_MatrixArgsZeroRoute matrixShiftBound B α Γ (suc amount) cutoff raw rejected
  have l := exact_MatrixArgsZeroRoute matrixShiftBound B α Γ amount cutoff raw rejected
  have combined := exact_MatrixArgsZeroRoute (boundInstance H) B α Γ arg depth z nilReject
  have result := exact_MatrixGapCancellationParent false H B α (A :: Γ) raw arg amount cutoff position
    z z raised expected (withHyp h A) (withHyp l A) (withHyp combined A)
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reports)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reports)⟩
  exact result.map Derivation.implicationIntroduction

#print axioms exact_MatrixGapCancellationAtoms
#print axioms exact_MatrixGapCancellationRejectedTerm
#print axioms exact_MatrixGapCancellationRejectedArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1
