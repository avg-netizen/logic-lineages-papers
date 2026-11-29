module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSupportProof (refl addZero)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawProofV1 (exact_OpenMatrixShiftCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2 (exact_CancellationAtRawUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenInstalledShiftCancellation : OpenInstalledShiftCancellation := by
  intro V headered B α Γ raw arg depth raised expected H typed hi lo
  obtain ⟨high⟩ := (exact_OpenInstalledMatrixShiftReport V headered B α Γ raw (suc depth) (suc raised) typed).mp hi
  obtain ⟨low⟩ := (exact_OpenInstalledMatrixShiftReport V headered B α Γ raw depth (suc expected) typed).mp lo
  have both := exact_OpenMatrixShiftCancellation H B α Γ raw
  obtain ⟨rule⟩ := exact_CancellationAtRawUse H raw arg depth z raised expected both
  let depth0 := OrdinaryArithmetic.addTerm depth z
  let P := singletonMatrixValue (boundInstance H)
  have done : D B Γ (programGraph P (suc expected) ![arg,depth0,raised]) :=
    ⟨Derivation.implicationElimination (Derivation.conjunctionLeft rule)
      (Derivation.conjunctionIntroduction high low)⟩
  unfold programGraph at done ⊢
  apply graphInputTransport B α 3 Γ _ (suc expected) ![arg,depth0,raised] ![arg,depth,raised] _ done
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl arg⟩
    (Fin.cases ⟨addZero depth⟩ (Fin.cases ⟨refl raised⟩ (fun j => Fin.elim0 j))) i

#print axioms exact_OpenInstalledShiftCancellation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationProofV1
