module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildTargetsV2

/-! The earlier lexical report reconstructs every literal bound body at the installed Q. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundReplayTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)

def BoundLambdaReplay : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T TV V₀ M : Program 1) (W : List ProbeTy),
    s.types = finiteCodes W → OpenRankTypeGuards W T TV →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx bind typ i result : OTerm α),
    let V := variableFrontSyntax TV (selectedValidity (boundSyntax TV V₀))
    let Q := joinedAuxiliaryWindow s (lexicalResultBase s seed T) T V TV (namedMeasureBase M)
    let raw := namedTerm 1 typ i
    Nonempty (Derivation B Γ (windowAt Q ctx result (lambdaTerm bind raw))) →
    Nonempty (Derivation B Γ (windowAt Q (rawCons bind ctx) typ raw)) ∧
    Nonempty (Derivation B Γ (eqn result (rawCons bind typ)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundReplayTargetsV2
