module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomOnEdgeProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverInterfaceProof

/-! Rigid raw leaves preserve any actual image across one selected edge. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRigidEdgeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomOnEdgeProof (atomObserver)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def SelectedMemoPreservesRigidLeaves : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1),
    let E := recursiveTypedMemo (joinedBiAuxBase s (boundEdgeFront X) base T V TV baseM)
    Preserves E atomObserver ∧ Preserves E boundObserver

def RigidEdgeIdentity : Prop :=
  ∀ (E : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r : OTerm α),
    Preserves E atomObserver → Preserves E boundObserver →
    Nonempty (Derivation B Γ (acceptEdge E ctx ty q r)) →
    (G B Γ atomicTest (suc z) ![q] ∨ G B Γ boundShape (suc z) ![q]) →
    Nonempty (Derivation B Γ (eqn q r))

def RigidEdgeImage : Prop :=
  ∀ (E : Program 4) (M : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dst result env q r value : OTerm α),
    Preserves E atomObserver → Preserves E boundObserver →
    Nonempty (Derivation B Γ (acceptEdge E ctx ty q r)) →
    (G B Γ atomicTest (suc z) ![q] ∨ G B Γ boundShape (suc z) ![q]) →
    Nonempty (Derivation B Γ (observed M ctx dst result env q value)) →
    Nonempty (Derivation B Γ (observed M ctx dst result env r value))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRigidEdgeTargetsV1
