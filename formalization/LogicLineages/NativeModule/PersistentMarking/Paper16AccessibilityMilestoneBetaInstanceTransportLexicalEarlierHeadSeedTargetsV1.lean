module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierHeadSeedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1 (earlierSeed)

def OpenLexicalEarlierOrdinarySeed : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV T : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head args reported parsed : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let raw := ordinaryKey head args
    D B Γ (lexicalReport P ctx raw reported) →
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (programGraph (earlierSeed (lexicalBase P) T) (suc reported) ![ctx,raw])

def OpenLexicalEarlierNumberedSeed : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV T : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head ty mark base extras reported parsed : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let raw := numberedTerm head ty mark base extras
    D B Γ (lexicalReport P ctx raw reported) →
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (programGraph (earlierSeed (lexicalBase P) T) (suc reported) ![ctx,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierHeadSeedTargetsV1
