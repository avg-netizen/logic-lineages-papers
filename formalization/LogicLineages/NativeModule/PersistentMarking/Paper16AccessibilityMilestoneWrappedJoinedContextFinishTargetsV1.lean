module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishTargetsV1

/-! Finish the original bounded comparison from a physical focused cut,
its two singleton cells, and the actual bounded child path. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel statTypeCap)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1 (StatBudgetReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)

def OpenContextFinishMultiset : Prop :=
  ∀ (C Q path : Program 3) (Base : Program 4) (s : Settings) (K : List Ty)
    (i coordinate : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b cap W childFuel keys rows sourceRaw sourceScratch source target kept removed
      mappedSource mappedTarget sortedSource sortedTarget keptKeys removedKeys addedKeys leftKeys rightKeys
      rawAdded seed childBefore childAfter cert : OTerm α),
    let T := numeral (statTypeCap K)
    let x := addressTerm ctx ty a
    let y := addressTerm ctx ty b
    let G := guardedChildLeast Q (memoFilteredLeast C Base s)
    D B Γ (programGraph (statOwnerCap C s) cap ![y,x]) →
    StatBudgetReports B Γ cap ctx T W childFuel keys rows →
    D B Γ (unary parsedPayload sourceScratch sourceRaw) →
    D B Γ (programGraph (addressSlots G (K.map encodeTy)) mappedSource ![sourceScratch,ctx]) →
    D B Γ (ltF sourceRaw cap) →
    D B Γ (unary coordinate source x) → D B Γ (unary coordinate target y) →
    StatMappedPermutations B Γ mappedSource mappedTarget keptKeys removedKeys addedKeys leftKeys rightKeys →
    D B Γ (unary sort sortedSource mappedSource) → D B Γ (unary sort sortedTarget mappedTarget) →
    D B Γ (unary (typedScratch i) (suc z) sortedSource) →
    D B Γ (unary (typedScratch i) (suc z) sortedTarget) →
    D B Γ (repackGraph source sortedSource) → D B Γ (repackGraph target sortedTarget) →
    D B Γ (repackGraph kept keptKeys) → D B Γ (repackGraph removed removedKeys) →
    D B Γ (consGraph removedKeys childBefore z) →
    D B Γ (consGraph addedKeys childAfter z) →
    D B Γ (consGraph rawAdded seed z) →
    D B Γ (ltF childBefore (suc (addressCapTerm cap ctx T))) →
    D B Γ (ltF childAfter (suc (addressCapTerm cap ctx T))) →
    D B Γ (accepts path childBefore cert childAfter) → D B Γ (ltF cert childFuel) →
    D B Γ (Accepted (multisetEarlier (dCore i path permutation) coordinate (statPairFuel C s K)) y x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishTargetsV1
