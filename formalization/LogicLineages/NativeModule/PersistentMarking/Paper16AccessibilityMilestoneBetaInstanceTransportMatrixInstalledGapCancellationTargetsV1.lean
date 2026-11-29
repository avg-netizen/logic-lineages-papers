module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)

/-- The actual installed H' shift loses one binder at any position in
its inserted gap, not only the top position. All graphs are physical
original-calculus reports of the same actual callbacks. -/
def OpenInstalledGapCancellation : Prop :=
  ∀ (V : Program 1), HeaderedSyntaxLeaf V →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount position raised expected : OTerm α),
    let H := shiftHitLiterals V (matrixShiftHit V)
    D B Γ (unary V (suc z) raw) → D B Γ (ltF position (suc amount)) →
    D B Γ (programGraph H (suc raised) ![raw,suc amount]) →
    D B Γ (programGraph H (suc expected) ![raw,amount]) →
    D B Γ (programGraph (singletonMatrixValue (boundInstance H))
      (suc expected) ![arg,position,raised])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationTargetsV1
