module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredFreshTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2 (HeadResultGrammar)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
  (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)

/-- The original intrinsic lexical report suffices for the actual
current joined window and its raw checker's three endpoint observations. -/
def OpenLexicalMeasuredRawReports : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV fallback : Program 1), HeadResultGrammar s Decl →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α),
      let P := typedTermPrograms s F Decl DA R TV HV
      let M := namedMeasureBase (actualTermMeasure fallback)
      let V := zeroShiftSyntax P.syntaxGuard TV
      let Va := unitAuxSyntax V TV
      let C := measuredStrictCover V TV M
      let T := selectedBiAuxType s (finiteTypeProgram s TV) TV
      let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase P)
      D B Γ (lexicalReport P ctx raw ty) →
      D B Γ (windowAt (lexicalFreshWindow s F Decl DA R TV HV M) ctx ty raw) ∧
        D B Γ (windowAt (coveredMemoWindow C s base T Va) ctx ty raw) ∧
        D B Γ (windowAt (strictSealedWindow C s base T) ctx ty raw) ∧
        D B Γ (unary Va (suc z) raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsTargetsV1
