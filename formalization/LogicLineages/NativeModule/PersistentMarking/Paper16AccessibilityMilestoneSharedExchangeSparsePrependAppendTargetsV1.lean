module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendDefinitions

/-! A dense prefix extended by one actual dense cell emits the same
sparse list as filling that very cell before the original suffix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSparsePrependAppendTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenSparsePrependAppendOne : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (front singleton head suffix extended out : OTerm α),
    D B Γ (consGraph singleton head z) →
    G B Γ append extended ![front,singleton] →
    (G B Γ sparsePrepend out ![front,rawCons head suffix] ↔
      G B Γ sparsePrepend out ![extended,suffix])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSparsePrependAppendTargetsV1
