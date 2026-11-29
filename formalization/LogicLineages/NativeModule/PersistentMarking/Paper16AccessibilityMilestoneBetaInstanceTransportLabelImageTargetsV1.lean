module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLabelImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (markInput labelOutput markPayload lowerPayload)

/-- Reassemble both original root-label certificates on the mapped base
and extra argument codes of arbitrary well-typed constructor images. -/
def OpenSelectedLabelImages : Prop :=
  ∀ (s : Settings) (base U : Program 2) (T V TV baseM : Program 1)
    (leaves : Nat → Program 3) (other : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx f ty k bs es : OTerm α),
    let typed := joinedAuxiliaryWindow s base T V TV baseM
    let leaf := withBetaLeaf (unitAuxSyntax V TV) U (headFrontLeaf leaves)
    let raw := selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback other)
    let qₘ := markInput f bs
    let rₘ := labelOutput f ty k bs z
    let qₗ := labelOutput f ty (suc k) bs es
    let rₗ := labelOutput f ty k bs es
    (D B Γ (windowAt typed ctx ty qₘ) → D B Γ (windowAt typed ctx ty rₘ) →
      D B Γ (programGraph (leaves 0) (suc z) ![qₘ,markPayload k,rₘ]) →
      D B Γ (programGraph raw (suc z) ![ctx,ty,qₘ,rootWitnessTerm (markPayload k),rₘ])) ∧
    (D B Γ (windowAt typed ctx ty qₗ) → D B Γ (windowAt typed ctx ty rₗ) →
      D B Γ (programGraph (leaves 1) (suc z) ![qₗ,lowerPayload,rₗ]) →
      D B Γ (programGraph raw (suc z) ![ctx,ty,qₗ,rootWitnessTerm lowerPayload,rₗ]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLabelImageTargetsV1
