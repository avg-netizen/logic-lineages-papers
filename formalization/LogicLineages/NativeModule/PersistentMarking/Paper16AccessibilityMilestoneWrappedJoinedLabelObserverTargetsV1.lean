module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof

/-! The finite label field used by the original Lower root survives selected
least normalization on the actual structural exchange. This is an open
object-graph observation with the original context, type, and least value. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

def numberedLabelStamp : Program 1 :=
  branch (header 5 5) (constantZero 1) (applyUnary .succ (field 2))

def numberedLabelObserver : Program 3 := unaryObserver numberedLabelStamp

def StructuralMemoPreservesNumberedLabel : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1),
    let X := structuralExchangeProgram P
    let Base := joinedBiAuxBase s X base T V TV baseM
    Preserves (recursiveTypedMemo Base) numberedLabelObserver

def NumberedLabelAtFilteredLeast : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty seed least output : OTerm α),
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc least) ![ctx,ty,seed]) →
    D B Γ (unary numberedLabelStamp output seed) → D B Γ (unary numberedLabelStamp output least)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1
