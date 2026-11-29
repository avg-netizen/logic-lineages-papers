module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentIntroTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSettingsGrammarGuardNumericTargets

/-! Replay a factored lexical report into its same measured and formed selected window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentReplayTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (coherentWindow)

def CoherentReplayNonAuxRows (s : Settings) (P : LexicalPrograms) (old : Program 2) (TV M : Program 1) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty prior : OTerm α),
    let raw := suc prior
    let V := zeroShiftSyntax P.syntaxGuard TV
    Nonempty (Derivation B Γ (unary termShape z raw)) →
    Nonempty (Derivation B Γ (lexicalReport P ctx raw ty)) →
    G B Γ old (suc ty) ![ctx,raw] ∧
    Nonempty (Derivation B Γ (coverageReport (measuredStrictCover V TV M) s ctx raw))

def CoherentWindowReplay : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV M : Program 1) (old : Program 2),
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    CoherentReplayNonAuxRows s P old TV M →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α),
      Nonempty (Derivation B Γ (lexicalReport P ctx raw ty)) →
      Nonempty (Derivation B Γ (windowAt (coherentWindow s P old V TV M) ctx ty raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentReplayTargetsV2
