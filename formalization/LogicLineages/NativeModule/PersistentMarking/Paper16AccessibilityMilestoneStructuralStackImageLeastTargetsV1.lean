module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof

/-! Lift least preservation from the installed memo to the physical frame image. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2 (frameImageObservation)

def FilteredMemoLeastPreserves : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings),
    let E := recursiveTypedMemo Base
    CanReverse Base →
    Preserves E (packedLeastOn C E s) →
    MemoSelectedReports C s Base →
    Preserves E (memoFilteredLeast C Base s)

def FrameImageLeastTransfer : Prop :=
  ∀ (E : Program 4) (L : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    Preserves E L →
    ∀ (ctx dst ty env q r a b value : OTerm α),
      G B Γ seed a ![env,q] →
      G B Γ seed b ![env,r] →
      (Nonempty (Derivation B Γ (eqn a b)) ∨ Nonempty (Derivation B Γ (acceptEdge E dst ty a b))) →
      Nonempty (Derivation B Γ (observed (frameImageObservation L seed) ctx dst ty env q value)) →
      Nonempty (Derivation B Γ (observed (frameImageObservation L seed) ctx dst ty env r value))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastTargetsV1
