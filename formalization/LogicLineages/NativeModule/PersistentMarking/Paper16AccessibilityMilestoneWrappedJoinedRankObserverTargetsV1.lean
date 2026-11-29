module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeDefinitions

/-! The constructor head rank on numbered endpoints is stable under
the actual lexical structural exchange and under its selected least. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankObserverTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (literalHeadExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

def zeroContextAddress : Program 1 :=
  .composition addressEmitter ![constantZero 1, constantZero 1, .projection 0]

def selectedRankAtRaw (S : Spine.Signature) (K : List Ty) : Program 1 :=
  applyUnary (headRank S K) zeroContextAddress

def numberedRankStamp (S : Spine.Signature) (K : List Ty) : Program 1 :=
  branch (header 5 5) (constantZero 1) (applyUnary .succ (selectedRankAtRaw S K))

def numberedRankObserver (S : Spine.Signature) (K : List Ty) : Program 3 :=
  unaryObserver (numberedRankStamp S K)

def StructuralMemoPreservesNumberedRank : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : ExchangeImagePrograms)
    (base : Program 2) (T V TV baseM : Program 1),
    let s := fixed S K
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    P.head = literalHeadExchange s.equivalentHeads →
    Preserves (recursiveTypedMemo Base) (numberedRankObserver S K)

def NumberedRankAtFilteredLeast : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : ExchangeImagePrograms)
    (base : Program 2) (T V TV baseM : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty seed least output : OTerm α),
    let s := fixed S K
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    P.head = literalHeadExchange s.equivalentHeads →
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc least) ![ctx,ty,seed]) →
    D B Γ (unary (numberedRankStamp S K) output seed) →
    D B Γ (unary (numberedRankStamp S K) output least)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankObserverTargetsV1
