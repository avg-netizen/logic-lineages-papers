module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSupportProof (addZero congSuc symm)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawProofV1 (exact_OpenMatrixShiftCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1 (exact_CancellationAtRawUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenInstalledGapCancellation : OpenInstalledGapCancellation := by
  intro V headers B α Γ raw arg amount position raised expected H typed bounded hi lo
  obtain ⟨high⟩ := (exact_OpenInstalledMatrixShiftReport V headers B α Γ raw (suc amount) (suc raised) typed).mp hi
  obtain ⟨low⟩ := (exact_OpenInstalledMatrixShiftReport V headers B α Γ raw amount (suc expected) typed).mp lo
  have all := exact_OpenMatrixShiftCancellation H B α Γ raw
  obtain ⟨rules⟩ := exact_CancellationAtRawUse H raw arg amount z position raised expected all
  obtain ⟨lower0⟩ := rightWeakAdd position z (body := B) (Gamma := Γ)
  have lower := orderRight z (congSuc (addZero position)) lower0
  obtain ⟨upper0⟩ := bounded
  have upper := orderRight position (congSuc (symm (addZero amount))) upper0
  exact ⟨Derivation.implicationElimination (Derivation.conjunctionLeft rules)
    (Derivation.conjunctionIntroduction (Derivation.conjunctionIntroduction lower upper)
      (Derivation.conjunctionIntroduction high low))⟩

#print axioms exact_OpenInstalledGapCancellation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationProofV1
