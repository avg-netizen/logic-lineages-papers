module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoUnfoldingProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralChildGuardEdgeProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalMeasuredExchangeThinOpenComposeProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverInterfaceProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeTargetsV1

/-! Reattach the literal measured comparator and all observers at the same joined-window edge. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralRoundObserverInterfaceProof (observe)
open NumberedWindowInternalMeasuredExchangeThinOpenTargets (accepted)

def OpenJoinedMeasuredNonAuxAttach : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r measure : OTerm α),
    let Va := unitAuxSyntax V TV
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let Base := joinedBiAuxBase s X base T V TV baseM
    let E := recursiveTypedMemo Base
    D B Γ (ltF z (pairTerm q r)) → D B Γ (ltF z (pairTerm r q)) →
    D B Γ (unary termShape z q) → D B Γ (unary termShape z r) →
    D B Γ (accepted (biAuxRawMemo X Va) q r) →
    D B Γ (accepted (biAuxRawMemo X Va) r q) →
    D B Γ (unary Va (suc z) q) → D B Γ (unary Va (suc z) r) →
    D B Γ (unary (chosenMeasure baseM) measure q) →
    D B Γ (unary (chosenMeasure baseM) measure r) →
    D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
    (∀ O ∈ childGuardObservers, ∃ v, D B Γ (observe O ctx ty q v) ∧ D B Γ (observe O ctx ty r v)) →
    D B Γ (acceptEdge E ctx ty q r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachTargetsV1
