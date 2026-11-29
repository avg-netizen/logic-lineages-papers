module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxiliaryParentProfileProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOptionTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalFactoredCoverTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1

/-! Use the actual same measured edge, guarded finite grammar option, and recursive typed selector. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxExchange)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalCoverSelectedGrammarOptionTargets (selectedGrammarOption)
open NumberedWindowInternalFactoredCoverTargets (factoredCover)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralAuxiliaryParentProfileProof (exact_OpenInstallObserverSuite)
open NumberedWindowInternalSparseScalarEdge (edge4 edgeCalls)
open NumberedWindowInternalSparseScalarEdgeOpenChecks (exact_OpenPackedScalarEdge)
open NumberedWindowInternalMeasuredExchangeThinOpenComposeProof (grammarTape putCover composeParents)
open NumberedWindowInternalMeasuredExchangeThinOpenTargets (accepted)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeProofV1 (exact_OpenNonAuxMemoBaseEquivalence)
open Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageFork exchangeImageUnaryRename exchangeImageGraphRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem measuredExchange (s : Settings) (X : Program 2) (V TV baseM : Program 1)
    (q r measure : OTerm α)
    (forward : D B Γ (accepted (biAuxRawMemo X (unitAuxSyntax V TV)) q r))
    (backward : D B Γ (accepted (biAuxRawMemo X (unitAuxSyntax V TV)) r q))
    (sq : D B Γ (unary (unitAuxSyntax V TV) (suc z) q))
    (sr : D B Γ (unary (unitAuxSyntax V TV) (suc z) r))
    (mq : D B Γ (unary (chosenMeasure baseM) measure q))
    (mr : D B Γ (unary (chosenMeasure baseM) measure r)) :
    D B Γ (accepted (selectedBiAuxExchange s X V TV baseM) q r) := by
  let M := chosenMeasure baseM
  let Va := unitAuxSyntax V TV
  let G := selectedGrammarOption
  let Y := biAuxRawMemo X Va
  let goal := accepted (selectedBiAuxExchange s X V TV baseM) q r
  apply programCases G (grammarTape s measure) goal
  intro β j Δ out keep generated
  simp only [grammarTape,tripleInputsRename,numeralRename] at generated
  let a := q.relabel j
  let b := r.relabel j
  let m := measure.relabel j
  have left := exchangeImageFork j Δ keep sq
  have right := exchangeImageFork j Δ keep sr
  have ml := exchangeImageFork j Δ keep mq
  have mr' := exchangeImageFork j Δ keep mr
  have lr := exchangeImageFork j Δ keep forward
  have rl := exchangeImageFork j Δ keep backward
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at left right ml mr'
  simp only [goal,accepted,exchangeImageGraphRename,sucRelabel,zRelabel] at lr rl ⊢
  have coverL := putCover Va M G s out a m left ml generated
  have coverR := putCover Va M G s out b m right mr' generated
  exact composeParents M Y (factoredCover Va M G) s a b m out lr rl ml mr' coverL coverR

theorem exact_OpenJoinedMeasuredNonAuxAttach : OpenJoinedMeasuredNonAuxAttach := by
  intro s X base T V TV baseM B α Γ ctx ty q r measure Va Q Base E
    positive reversePositive plainQ plainR rawQ rawR validQ validR measureQ measureR typedQ typedR observed
  let X' := selectedBiAuxExchange s X V TV baseM
  let Core := edge4 X' Q
  have exchange := measuredExchange s X V TV baseM q r measure rawQ rawR validQ validR measureQ measureR
  obtain ⟨calls⟩ := exact_OpenPackedScalarEdge X' Q B α Γ ctx ty q r
  obtain ⟨x⟩ := exchange
  obtain ⟨q'⟩ := typedQ
  obtain ⟨r'⟩ := typedR
  have packed : D B Γ (acceptEdge Core ctx ty q r) :=
    ⟨Derivation.implicationElimination (Derivation.conjunctionRight calls)
      (Derivation.conjunctionIntroduction x (Derivation.conjunctionIntroduction q' r'))⟩
  have same : D B Γ (acceptEdge Base ctx ty q r) :=
    exact_OpenInstallObserverSuite Core childGuardObservers ctx ty q r packed observed
  exact (exact_OpenNonAuxMemoBaseEquivalence Base B α Γ ctx ty q r positive reversePositive plainQ plainR).mpr same

#print axioms exact_OpenJoinedMeasuredNonAuxAttach

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachProofV1
