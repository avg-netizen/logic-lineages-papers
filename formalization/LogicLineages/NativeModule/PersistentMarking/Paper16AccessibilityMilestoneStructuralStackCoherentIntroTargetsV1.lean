module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof

/-! Introduction retains both the original formed value and the physical measured coverage. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (coherentWindow)

def CoherentNonAuxWindowIntro : Prop :=
  ∀ (s : Settings) (P : LexicalPrograms) (old : Program 2) (V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty prior : OTerm α),
    let raw := suc prior
    Nonempty (Derivation B Γ (unary termShape z raw)) →
    G B Γ old (suc ty) ![ctx,raw] →
    Nonempty (Derivation B Γ (lexicalReport P ctx raw ty)) →
    Nonempty (Derivation B Γ (coverageReport (measuredStrictCover V TV M) s ctx raw)) →
    Nonempty (Derivation B Γ (unary (unitAuxSyntax V TV) (suc z) raw)) →
    Nonempty (Derivation B Γ (windowAt (coherentWindow s P old V TV M) ctx ty raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentIntroTargetsV1
