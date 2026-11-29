module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonTargetsV1

/-! The two exact transparent original label steps yield the literal
own-run used before wrapping their actual common lambda prefix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (forwardLabelLeaf markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)

def OpenStatLabelOwn : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV M Ann Decl : Program 1) (U : Program 2)
    (origin leaves : Nat → Program 3),
    let Q := joinedAuxiliaryWindow s base T V TV M
    let Va := unitAuxSyntax V TV
    let leaf := withBetaLeaf Va U
      (headFrontLeaf (fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))))
    let other := headOther (typedConstructorFrames Ann)
    let O := ownRun (atomicRoot (root (leafAtAuxiliary leaf))) (fullLambdaFallback other)
    leaves 0 = forwardLabelLeaf Va Decl origin 0 →
    leaves 1 = forwardLabelLeaf Va Decl origin 1 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty head stored stamp bs es : OTerm α),
      let a := markInput head bs
      let b := labelOutput head stored stamp bs z
      let q := labelOutput head stored (suc stamp) bs es
      let r := labelOutput head stored stamp bs es
      (D B Γ (unary Decl stored head) → D B Γ (windowAt Q ctx ty a) → D B Γ (windowAt Q ctx ty b) →
        D B Γ (programGraph O (suc z) ![a,rootWitnessTerm (markPayload stamp),b])) ∧
      (D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
        D B Γ (programGraph O (suc z) ![q,rootWitnessTerm lowerPayload,r]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnTargetsV1
