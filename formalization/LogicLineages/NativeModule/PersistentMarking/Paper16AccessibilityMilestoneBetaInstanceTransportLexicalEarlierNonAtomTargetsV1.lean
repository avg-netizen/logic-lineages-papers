module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedTypeWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaBoundCoherenceTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverHeadWindowTargets (grammarHeadAt grammarHeadBase)
open NumberedWindowInternalCoverFittedInductionDispatchTargets (fittedWindowBase)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeBase numberedTypeWindow)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1 (nullaryHeadBase)

def earlierSeed (seed : Program 2) (T : Program 1) : Program 2 :=
  nullaryHeadBase (bottomFrontWindow T seed)

def earlierFitted (s : Settings) (base : Program 2) : Program 2 :=
  fittedWindowBase s (grammarHeadBase s (numberedTypeBase s base))

def OpenEarlierLambdaWindow : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx dom child result : OTerm α),
    D B Γ (programGraph seed (suc result) ![ctx,lambdaTerm dom child]) →
    D B Γ (windowGraph (numberedTypeWindow s (earlierSeed seed T) T) ctx result (lambdaTerm dom child))

def OpenEarlierOrdinaryWindow : Prop :=
  ∀ (s : Settings) (base : Program 2) (T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx head args result : OTerm α),
    D B Γ (programGraph base (suc result) ![ctx,ordinaryKey head args]) →
    D B Γ (unary (grammarHeadAt s) (suc z) head) →
    D B Γ (windowGraph (numberedTypeWindow s base T) ctx result (ordinaryKey head args))

def OpenEarlierNumberedWindow : Prop :=
  ∀ (s : Settings) (base : Program 2) (T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx head ty k left right result : OTerm α),
    D B Γ (programGraph base (suc result) ![ctx,numberedTerm head ty k left right]) →
    D B Γ (unary (grammarHeadAt s) (suc z) head) →
    D B Γ (unary (grammarTypeAt s) (suc z) ty) →
    D B Γ (windowGraph (numberedTypeWindow s base T) ctx result (numberedTerm head ty k left right))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1
