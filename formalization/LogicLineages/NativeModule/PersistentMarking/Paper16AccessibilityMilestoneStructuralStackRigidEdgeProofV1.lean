module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRigidEdgeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEdgeObserversProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralChildGuardEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Exact identity after the physical atom and bound stamp checks.
Frozen target SHA-256 `a74b74541b4542bec56f4d58babf0a8b8852001cc4f2d0b87c804cafd40656e5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRigidEdgeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename successorValue valueUnique)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn eqnRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomOnEdgeProof
  (atomObserver atomicStamp exact_OpenAtomStampPositive exact_OpenAtomObserverIntro exact_OpenAtomObserverElim)
open NumberedWindowInternalLiteralTypedDualMemoProof (exact_OpenDualContextMemoBase)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralEdgeObserversProof (exact_OpenInstalledObserver)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront)
open Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoProofV1 (exact_SelectedMemoPreservesBound)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundStamp)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRigidEdgeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem stampInjects (shape : Program 1) (q r : OTerm α)
    (stamp : G B Γ (branch shape (constantZero 1) .succ) (suc q) ![r]) :
    Nonempty (Derivation B Γ (eqn q r)) := by
  apply optionGraphCases shape ![r] (eqn q r)
  · intro β j Δ keep absent
    rw [eqnRelabel]
    rw [inputsRename] at absent
    have held := renameInto stamp j Δ keep
    rw [programRename,inputsRename,sucRelabel] at held
    have zero := zeroBranchElim shape (constantZero 1) .succ (suc (q.relabel j))
      ![r.relabel j] absent held
    obtain ⟨bad⟩ := valueUnique (constantZero 1) (suc (q.relabel j)) z ![r.relabel j]
      zero (constantZeroValue ![r.relabel j])
    exact ⟨.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ event keep accepted
    rw [eqnRelabel]
    rw [inputsRename] at accepted
    have held := renameInto stamp j Δ keep
    rw [programRename,inputsRename,sucRelabel] at held
    have next := successorBranchElim shape (constantZero 1) .succ (suc (q.relabel j))
      event ![r.relabel j] accepted held
    exact (valueUnique .succ (suc (q.relabel j)) (suc (r.relabel j)) ![r.relabel j]
      next (successorValue ![r.relabel j])).map cancelSuc

theorem exact_SelectedMemoPreservesRigidLeaves : SelectedMemoPreservesRigidLeaves := by
  intro s X base T V TV baseM E
  let Base := joinedBiAuxBase s (boundEdgeFront X) base T V TV baseM
  have atomGuard : Preserves Base atomObserver :=
    exact_OpenInstalledObserver _ childGuardObservers atomObserver (by simp [childGuardObservers])
  refine ⟨?_,exact_SelectedMemoPreservesBound s X base T V TV baseM⟩
  intro B α Γ ctx ty q r val edge value
  exact atomGuard B α Γ ctx ty q r val
    (exact_OpenDualContextMemoBase Base (typedMemoStage Base) B α Γ ctx ty q r edge) value

theorem exact_RigidEdgeIdentity : RigidEdgeIdentity := by
  intro E B α Γ ctx ty q r atoms bounds edge shape
  rcases shape with atomic | bound
  · have initial := exact_OpenAtomObserverIntro ctx ty q (suc q)
      (exact_OpenAtomStampPositive q z atomic)
    have carried := atoms B α Γ ctx ty q r (suc q) edge initial
    exact stampInjects _ q r (exact_OpenAtomObserverElim ctx ty r (suc q) carried)
  · have initial : G B Γ boundStamp (suc q) ![q] :=
      successorBranchIntro boundShape (constantZero 1) .succ (suc q) z ![q] bound (successorValue ![q])
    have carried := bounds B α Γ ctx ty q r (suc q) edge
      (exact_OpenUnaryObserverIntro boundStamp ctx ty q (suc q) initial)
    exact stampInjects _ q r (exact_OpenUnaryObserverElim boundStamp ctx ty r (suc q) carried)

theorem exact_RigidEdgeImage : RigidEdgeImage := by
  intro E M B α Γ ctx ty dst result env q r value atoms bounds edge shape held
  have equal := exact_RigidEdgeIdentity E B α Γ ctx ty q r atoms bounds edge shape
  exact headTransport M value q r ![ctx,dst,result,env] equal held

#print axioms exact_SelectedMemoPreservesRigidLeaves
#print axioms exact_RigidEdgeIdentity
#print axioms exact_RigidEdgeImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRigidEdgeProofV1
