module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWindowTargetsV1

/-! Actual bound bodies in the same selected lexical lambda window. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)

def BoundLambdaChildAtSelectedWindow : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T TV V₀ M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx bind typ i result : OTerm α),
    let V := variableFrontSyntax TV (selectedValidity (boundSyntax TV V₀))
    let Q := joinedAuxiliaryWindow s (lexicalResultBase s seed T) T V TV (namedMeasureBase M)
    let raw := namedTerm 1 typ i
    let pushed := rawCons bind ctx
    Nonempty (Derivation B Γ (literalMembership s.types typ)) →
    Nonempty (Derivation B Γ (unary T (suc z) typ)) →
    Nonempty (Derivation B Γ (unary TV (suc z) typ)) →
    Nonempty (Derivation B Γ (programGraph slotCheck (suc z) ![i,pushed,typ])) →
    Nonempty (Derivation B Γ (windowAt Q ctx result (lambdaTerm bind raw))) →
    Nonempty (Derivation B Γ (windowAt Q pushed typ raw))

def BoundZeroLambdaChildAtSelectedWindow : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T TV V₀ M : Program 1) (W : List ProbeTy),
    s.types = finiteCodes W → OpenRankTypeGuards W T TV →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx bind result : OTerm α),
    let V := variableFrontSyntax TV (selectedValidity (boundSyntax TV V₀))
    let Q := joinedAuxiliaryWindow s (lexicalResultBase s seed T) T V TV (namedMeasureBase M)
    let raw := namedTerm 1 bind z
    Nonempty (Derivation B Γ (windowAt Q ctx result (lambdaTerm bind raw))) →
    Nonempty (Derivation B Γ (windowAt Q (rawCons bind ctx) bind raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildTargetsV2
