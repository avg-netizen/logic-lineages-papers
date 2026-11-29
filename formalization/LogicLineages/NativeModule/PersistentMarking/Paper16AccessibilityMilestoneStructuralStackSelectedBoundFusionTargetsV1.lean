module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedOlderRunsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

/-! The complete literal bound policy on the same old and pushed matrix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedBoundFusionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1 (fusionBoundPolicy)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)

def SelectedBoundFusion : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V₀ TV M cv : Program 1) (L : Program 3) (codes : List Nat),
    let V := zeroShiftSyntax V₀ TV
    let Va := unitAuxSyntax V TV
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let scalar := finiteScalar (addressScalar cv TV (joinedAuxiliaryWindow s base T V TV M) L) codes
    HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (src dst old entryTy address arg : OTerm α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst old] →
    G B Γ rawLeast arg ![address] →
    G B Γ Va (suc z) ![arg] →
    Nonempty (Derivation B Γ (fusionBoundPolicy (stackMatrixBound H)
      (boundInstance H) (stackMatrixBound H) old arg (rawCons (rawCons entryTy address) old)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedBoundFusionTargetsV1
