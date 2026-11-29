module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomObserverTargetsV2

/-! All three original atomic-lambda observers are stable for the same
literal structural exchange installed in the joined recursive memo. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1 (AtomicBody)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomObserverTargetsV2 (lambdaAtomObserver)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

def StructuralMemoPreservesLambdaAtom : Prop :=
  ∀ (s : Settings) (atom : AtomicBody) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1),
    let X := structuralExchangeProgram P
    let Base := joinedBiAuxBase s X base T V TV baseM
    Preserves (recursiveTypedMemo Base) (lambdaAtomObserver atom)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV1
