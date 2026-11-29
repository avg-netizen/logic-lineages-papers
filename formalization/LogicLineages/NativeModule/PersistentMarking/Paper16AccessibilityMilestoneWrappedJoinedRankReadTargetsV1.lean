module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankObserverTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets

/-! The original constructor rank comparison at the actual filtered least
addresses of a Lower pair with its exact observed raw endpoint fields. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (literalHeadExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1 (LowerEndpointReports)

def LowerRanksAtFilteredLeast : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : ExchangeImagePrograms) (base : Program 2)
    (T V TV baseM : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r src dst f k l bs es g k' l' bs' es' : OTerm α),
    let s := fixed S K
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    let L := memoFilteredLeast C Base s
    P.head = literalHeadExchange s.equivalentHeads →
    D B Γ (programGraph L (suc src) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc dst) ![ctx,ty,r]) →
    LowerEndpointReports B Γ q r f k l bs es g k' l' bs' es' →
    D B Γ (Accepted (compareValues equalityTest (headRank S K))
      (addressTerm ctx ty dst) (addressTerm ctx ty src))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankReadTargetsV1
