module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishTargetsV1

/-! Consume the two real moving coordinates and the exact focused cut.
The original path-size obligation remains on the genuine child path. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMultisetTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel statTypeCap)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2 (FocusScratchCut)
open Paper16AccessibilityMilestoneWrappedJoinedContextMovingTargetsV1 (ContextMovingReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1 (StatBudgetReports)

def OpenContextMultisetAtStreams : Prop :=
  ∀ (C Q path : Program 3) (Base : Program 4) (s : Settings) (K : List Ty)
    (i : Program 1) (extra : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b cap W childFuel keys rows sourceRaw sourceScratch targetScratch
      childLeft childRight childBefore childAfter cert : OTerm α)
    (mapped sorted coordinate : Fin 2 → OTerm α),
    let T := numeral (statTypeCap K)
    let x := addressTerm ctx ty a
    let y := addressTerm ctx ty b
    let types := K.map encodeTy
    let G := guardedChildLeast Q (memoFilteredLeast C Base s)
    D B Γ (programGraph (statOwnerCap C s) cap ![y,x]) →
    StatBudgetReports B Γ cap ctx T W childFuel keys rows →
    D B Γ (unary parsedPayload sourceScratch sourceRaw) → D B Γ (ltF sourceRaw cap) →
    ContextMovingReports i G types extra B Γ ctx ty ![a,b] ![sourceScratch,targetScratch] mapped sorted coordinate →
    D B Γ (FocusScratchCut childLeft childRight sourceScratch targetScratch) →
    D B Γ (programGraph (childAddress G types) (suc childBefore) ![ctx,childLeft]) →
    D B Γ (programGraph (childAddress G types) (suc childAfter) ![ctx,childRight]) →
    D B Γ (ltF (suc childBefore) (suc (addressCapTerm cap ctx T))) →
    D B Γ (ltF (suc childAfter) (suc (addressCapTerm cap ctx T))) →
    D B Γ (accepts path (suc childBefore) cert (suc childAfter)) → D B Γ (ltF cert childFuel) →
    D B Γ (Accepted (multisetEarlier (dCore i path permutation) (coordinateBag i G types extra)
      (statPairFuel C s K)) y x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMultisetTargetsV1
