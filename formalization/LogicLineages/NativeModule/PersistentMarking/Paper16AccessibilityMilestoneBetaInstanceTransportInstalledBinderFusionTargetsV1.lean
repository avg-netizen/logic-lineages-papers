module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1 (fusionBoundPolicy)

/-- Raw binder diagonal on the same actual lambda image, pushed raw
stack and installed U. Exposes the observed image's literal child and
identifies every positive installed beta result there with the pushed
stack result, before either result is sent to the common least selector. -/
def InstalledBinderFusion : Prop :=
  ∀ (V : Program 1) (H : Program 2) (F J : Program 3), HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (env arg push binder sourceBody lambdaImage pushedImage : OTerm α) (goal : Formula α),
    let K := boundInstance (shiftHitLiterals V H)
    D B Γ (fusionBoundPolicy F K J env arg push) →
    D B Γ (programGraph (singletonMatrixValue F) (suc lambdaImage) ![env,z,lambdaTerm binder sourceBody]) →
    D B Γ (programGraph (singletonMatrixValue J) (suc pushedImage) ![push,z,sourceBody]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (child : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (lambdaImage.relabel j) (lambdaTerm (binder.relabel j) child)) →
      D B Δ (programGraph (singletonMatrixValue F) (suc child)
        ![env.relabel j,suc z,sourceBody.relabel j]) →
      (∀ (result : OTerm β),
        D B Δ (programGraph (matrixBetaAt V H) (suc result) ![arg.relabel j,child]) →
        D B Δ (eqn result (pushedImage.relabel j))) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionTargetsV1
