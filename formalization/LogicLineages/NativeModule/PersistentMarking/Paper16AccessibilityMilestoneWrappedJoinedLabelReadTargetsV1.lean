module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets

/-! The original label comparison on actual canonical constructor addresses.
The physical endpoint terms and their least calls remain arbitrary open. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted labelEarlier)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1 (numberedLabelStamp)

def NumberedLabelStampReads : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q label : OTerm α),
    D B Γ (unary numberedLabelStamp (suc label) q) →
    D B Γ (unary (header 5 5) (suc z) q ⊓ unary (field 2) label q)

def NumberedLabelComparisonAtFilteredLeast : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r src dst before after : OTerm α),
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    let L := memoFilteredLeast C Base s
    D B Γ (programGraph L (suc src) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc dst) ![ctx,ty,r]) →
    D B Γ (unary (header 5 5) (suc z) q ⊓ unary (field 2) before q) →
    D B Γ (unary (header 5 5) (suc z) r ⊓ unary (field 2) after r) →
    D B Γ (Accepted ltTest after before) →
    D B Γ (Accepted labelEarlier (addressTerm ctx ty dst) (addressTerm ctx ty src))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadTargetsV1
