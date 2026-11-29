module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateTargetsV1

/-! Close the original source-selected Stat multiset comparison from the
real constructed rows, mapped cut and actual installed fuel. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (insertionCapTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel statTypeCap)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1 (StatBudgetReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2 (StatInsertList)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)

def OpenStatFinishMultiset : Prop :=
  ∀ (C path : Program 3) (s : Settings) (K : List Ty) (i coordinate : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b cap W childFuel keys rows source target kept removed
      mappedSource mappedTarget sortedSource sortedTarget keptKeys removedKeys addedKeys leftKeys rightKeys
      added count head tail : OTerm α),
    let T := numeral (statTypeCap K)
    let x := addressTerm ctx ty a
    let y := addressTerm ctx ty b
    D B Γ (programGraph (statOwnerCap C s) cap ![y,x]) →
    StatBudgetReports B Γ cap ctx T W childFuel keys rows →
    D B Γ (unary coordinate source x) → D B Γ (unary coordinate target y) →
    StatMappedPermutations B Γ mappedSource mappedTarget keptKeys removedKeys addedKeys leftKeys rightKeys →
    D B Γ (unary sort sortedSource mappedSource) → D B Γ (unary sort sortedTarget mappedTarget) →
    D B Γ (unary (typedScratch i) (suc z) sortedSource) →
    D B Γ (unary (typedScratch i) (suc z) sortedTarget) →
    D B Γ (repackGraph source sortedSource) → D B Γ (repackGraph target sortedTarget) →
    D B Γ (repackGraph kept keptKeys) → D B Γ (repackGraph removed removedKeys) →
    D B Γ (consGraph removedKeys head tail) →
    D B Γ (unary poolLength count added) → D B Γ (ltF count (suc cap)) →
    D B Γ (ltF kept (suc keys)) → D B Γ (ltF removed (suc keys)) →
    D B Γ (StatInsertList path added addedKeys removed (insertionCapTerm cap ctx T childFuel)) →
    D B Γ (Accepted (multisetEarlier (dCore i path permutation) coordinate (statPairFuel C s K)) y x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishTargetsV1
