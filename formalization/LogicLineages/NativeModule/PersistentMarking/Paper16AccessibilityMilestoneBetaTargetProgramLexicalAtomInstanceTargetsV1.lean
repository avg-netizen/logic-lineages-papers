module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRankForwardRowsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalAtomInstanceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (ActualPrecedingLambdaChild)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1 (selectedSingleton)

/-- Substitution of the actual argument for the newest lexical variable
has its physically typed outer output, using the installed syntax,
bound slot, and singleton programs. -/
def LexicalNewestInstance : Prop :=
  ∀ (s : Settings) (W : List ProbeTy) (base H : Program 2) (seed : Program 3)
    (T TV seedV seedM : Program 1),
    let V := variableFrontSyntax TV (selectedValidity (boundSyntax TV seedV))
    let U := selectedSingleton (unitAuxSyntax V TV) H seed
    let Q := joinedAuxiliaryWindow s (lexicalResultBase s base T) T V TV (namedMeasureBase seedM)
    s.types = finiteCodes W → OpenRankTypeGuards W T TV →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx bind ty result cod arg : OTerm α),
    let body := namedTerm 1 ty z
    ActualPrecedingLambdaChild s base T B Γ ctx bind body result cod →
    D B Γ (windowAt Q ctx bind arg) →
    D B Γ (programGraph U (suc arg) ![arg,body]) ∧ D B Γ (windowAt Q ctx cod arg)

/-- A genuinely free body survives substitution unchanged and remains
typed at the actual outer context. -/
def LexicalRetainedFreeInstance : Prop :=
  ∀ (s : Settings) (W : List ProbeTy) (base H : Program 2) (seed : Program 3)
    (T TV seedV seedM : Program 1),
    let V := variableFrontSyntax TV seedV
    let U := selectedSingleton (unitAuxSyntax V TV) H seed
    let Q := joinedAuxiliaryWindow s (lexicalResultBase s base T) T V TV (namedMeasureBase seedM)
    s.types = finiteCodes W → OpenRankTypeGuards W T TV →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx bind ty name result cod arg parsed : OTerm α),
    let body := namedTerm 0 ty name
    ActualPrecedingLambdaChild s base T B Γ ctx bind body result cod →
    D B Γ (unary parser (suc parsed) ctx) →
    D B Γ (windowAt Q ctx bind arg) →
    D B Γ (programGraph U (suc body) ![arg,body]) ∧ D B Γ (windowAt Q ctx cod body)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalAtomInstanceTargetsV1
