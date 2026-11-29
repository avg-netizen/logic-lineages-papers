module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)

/-- The old entry shifted beneath an additional binder, then opened by
the actual singleton at that depth, gives exactly the old entry shifted
at the original depth. Both hit graphs are from the actual installed H'. -/
def OpenInstalledShiftCancellation : Prop :=
  ∀ (V : Program 1), HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (raw arg depth raised expected : OTerm α),
      let H := shiftHitLiterals V (matrixShiftHit V)
      D B Γ (unary V (suc z) raw) →
      D B Γ (programGraph H (suc raised) ![raw,suc depth]) →
      D B Γ (programGraph H (suc expected) ![raw,depth]) →
      D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected) ![arg,depth,raised])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationTargetsV1
