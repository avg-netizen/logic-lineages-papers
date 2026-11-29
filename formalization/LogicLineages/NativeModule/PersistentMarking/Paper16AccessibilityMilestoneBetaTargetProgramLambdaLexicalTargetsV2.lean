module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (ActualPrecedingLambdaChild lambdaLexicalBase)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase IntrinsicResultSupported)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)

/-- Keep both existing leaf fronts and expose the lexical body report
at a lambda using the original numeric intrinsic in the prior window. -/
def lexicalResultBase (s : Settings) (seed : Program 2) (T : Program 1) : Program 2 :=
  finiteResultBase s (variableFrontWindow T
    (boundFrontWindow T (lambdaClipWindow (atomTypeFront (lambdaLexicalBase s seed T)))))

def LexicalResultBaseFit : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T : Program 1),
    GrammarTypeInclusion s → IntrinsicResultSupported s →
    IntrinsicWindowCalibrated s seed → TypeGuardCalibrated s T →
    IntrinsicWindowCalibrated s (lexicalResultBase s seed T)

def LexicalResultLambdaChild : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx bind body result : OTerm α) (goal : Formula α),
    let base := lexicalResultBase s seed T
    let Q := joinedAuxiliaryWindow s base T V TV M
    D B Γ (windowAt Q ctx result (lambdaTerm bind body)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cod : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      ActualPrecedingLambdaChild s seed T B Δ (ctx.relabel j) (bind.relabel j)
        (body.relabel j) (result.relabel j) cod →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2
