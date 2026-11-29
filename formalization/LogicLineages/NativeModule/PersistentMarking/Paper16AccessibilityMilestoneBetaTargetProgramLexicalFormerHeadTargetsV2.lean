module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierHeadSeedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1 (nullaryResultBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)

def HeadResultGrammar (s : Settings) (Decl : Program 1) : Prop :=
  ∀ head ∈ s.window.2, evaluate Decl (head ::ᵥ nil) ∈ s.types

def FixedHeadResultGrammar : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (Decl : Program 1), DeclarationTypeFit Decl →
    HeadResultGrammar (fixed S K) Decl

def OpenLexicalFormerOrdinary : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1), HeadResultGrammar s Decl →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx head args ty parsed : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let raw := ordinaryKey head args
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (lexicalReport P ctx raw ty) →
    D B Γ (programGraph (nullaryResultBase s (lexicalBase P) Tg) (suc ty) ![ctx,raw])

def OpenLexicalFormerNumbered : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx head ty mark args extras reported parsed : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let raw := numberedTerm head ty mark args extras
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (lexicalReport P ctx raw reported) →
    D B Γ (programGraph (nullaryResultBase s (lexicalBase P) Tg) (suc reported) ![ctx,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2
