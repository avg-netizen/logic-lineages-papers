module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentReplayTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1 (nullaryResultBase)
open Paper16AccessibilityMilestoneStructuralStackCoherentReplayTargetsV2 (CoherentReplayNonAuxRows)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2 (HeadResultGrammar)

def OpenLexicalFormerNonAux : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV : Program 1), HeadResultGrammar s Decl →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx raw ty : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    D B Γ (unary termShape z raw) →
    D B Γ (lexicalReport P ctx raw ty) →
    D B Γ (programGraph (nullaryResultBase s (lexicalBase P) Tg) (suc ty) ![ctx,raw])

def OpenLexicalNonAuxCoverage (s : Settings) (P : LexicalPrograms) (TV M : Program 1) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx raw ty : OTerm α),
    let V := zeroShiftSyntax P.syntaxGuard TV
    D B Γ (unary termShape z raw) →
    D B Γ (lexicalReport P ctx raw ty) →
    D B Γ (coverageReport (measuredStrictCover V TV M) s ctx raw)

def OpenLexicalFormerReplayRows : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV M : Program 1), HeadResultGrammar s Decl →
    let P := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    OpenLexicalNonAuxCoverage s P TV M →
    CoherentReplayNonAuxRows s P (nullaryResultBase s (lexicalBase P) Tg) TV M

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerTargetsV3
