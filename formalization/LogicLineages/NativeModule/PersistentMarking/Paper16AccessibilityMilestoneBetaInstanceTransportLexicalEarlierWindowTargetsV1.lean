module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierTypedAtomsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierHeadSeedTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAuxTargetsV1 (earlierLexicalWindow)

def OpenLexicalToEarlierWindow : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx raw ty : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx raw ty) →
    D B Γ (windowAt (earlierLexicalWindow s P TV) ctx ty raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierWindowTargetsV1
