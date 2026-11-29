module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedBoundFusionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionTargetsV1

/-! Actual lambda instances share the same physical bound policy and singleton. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedBinderDiagonalTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)

def AdmittedBinderDiagonal : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V₀ TV M cv : Program 1) (L : Program 3) (codes : List Nat),
    let V := zeroShiftSyntax V₀ TV
    let Va := unitAuxSyntax V TV
    let H₀ := matrixShiftHit Va
    let H := shiftHitLiterals Va H₀
    let U := matrixBetaAt Va H₀
    let i := finiteScalar (addressScalar cv TV (joinedAuxiliaryWindow s base T V TV M) L) codes
    HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (src dst env binder body ty q r selected address pushedImage : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (addressReport q src ty (lambdaTerm binder body))) →
    Nonempty (Derivation B Γ (addressReport r dst ty selected)) →
    G B Γ (stackInstance i (admittedFrameCore i L (stackMatrixFrameSeed H))) (suc z)
      ![frameTerm src dst env,q,r] →
    G B Γ i (suc z) ![address] →
    G B Γ (stackMatrixSeed H) (suc pushedImage)
      ![rawCons (rawCons binder address) env,z,body] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (arg child : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ rawLeast arg ![address.relabel j] →
      G B Δ (stackMatrixSeed H) (suc child) ![env.relabel j,suc z,body.relabel j] →
      G B Δ L (suc (selected.relabel j)) ![dst.relabel j,ty.relabel j,lambdaTerm (binder.relabel j) child] →
      (∀ result : OTerm β, G B Δ U (suc result) ![arg,child] →
        Nonempty (Derivation B Δ (eqn result (pushedImage.relabel j)))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedBinderDiagonalTargetsV1
