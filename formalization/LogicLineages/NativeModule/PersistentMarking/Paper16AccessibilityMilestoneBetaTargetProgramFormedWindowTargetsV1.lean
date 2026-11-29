module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNormalizedAuxSyntaxProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredScratchProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (ActualPrecedingLambdaChild)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeWindow)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase IntrinsicResultSupported)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2 (lambdaFormationBase windowTypeTerm)

/-- The same finite front, with the literal lambda branch exposed in
both directions. The earlier seed and the ordinary and numbered
dispatches retain their original roles. -/
def formedResultBase (s : Settings) (seed : Program 2) (T : Program 1) : Program 2 :=
  finiteResultBase s (variableFrontWindow T
    (boundFrontWindow T (lambdaClipWindow (atomTypeFront (lambdaFormationBase s seed T)))))

def FormedResultBaseFit : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T : Program 1),
    GrammarTypeInclusion s → IntrinsicResultSupported s →
    IntrinsicWindowCalibrated s seed → TypeGuardCalibrated s T →
    IntrinsicWindowCalibrated s (formedResultBase s seed T)

def OpenFormedLambdaWindow : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx dom cod child : OTerm α),
    let raw := lambdaTerm dom child
    let result := rawCons dom cod
    let base := formedResultBase s seed T
    let Q := joinedAuxiliaryWindow s base T V TV M
    let C := measuredStrictCover V TV M
    D B Γ (memberGraph (typesTerm s α) dom) →
    D B Γ (unary T (suc z) dom) →
    D B Γ (memberGraph (windowTypeTerm s α) result) →
    D B Γ (memberGraph (typesTerm s α) result) →
    D B Γ (windowGraph (numberedTypeWindow s seed T) (rawCons dom ctx) cod child) →
    D B Γ (unary (unitAuxSyntax V TV) (suc z) raw) →
    D B Γ (coverageReport C s ctx raw) →
    D B Γ (windowAt Q ctx result raw)

def OpenFormedLambdaChild : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom child result : OTerm α) (goal : Formula α),
    let base := formedResultBase s seed T
    let Q := joinedAuxiliaryWindow s base T V TV M
    D B Γ (windowAt Q ctx result (lambdaTerm dom child)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cod : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      ActualPrecedingLambdaChild s seed T B Δ (ctx.relabel j) (dom.relabel j)
        (child.relabel j) (result.relabel j) cod →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
