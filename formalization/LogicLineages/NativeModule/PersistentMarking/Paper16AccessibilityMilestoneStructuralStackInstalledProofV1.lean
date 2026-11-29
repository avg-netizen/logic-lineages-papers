module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackInstalledTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

/-! Actual stack assembly on one already selected window.
Target SHA-256 `b254a3c0faf0af9130b7ad46f97bb77d8c3e230bbd1ded437e6bcb59610abe5c`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackInstalledProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open Paper16AccessibilityMilestoneRawDepthProofV3 (exact_RawStackDepthRows)
open Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1 (stackAddressCore)
open Paper16AccessibilityMilestoneStructuralStackAddressNumericProofV1 (exact_ConcreteStackContextProgram)
open Paper16AccessibilityMilestoneStructuralStackInstalledTargetsV1
open Paper16AccessibilityMilestoneStructuralStackProofV2 (exact_StackPushRead exact_ConcreteStackBoundaryRows)
open Paper16AccessibilityMilestoneStructuralStackRawProofV1 (exact_ConcreteRawStackProgram)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (structuralStack)

attribute [local irreducible] programGraph

theorem exact_PushedStackTargetContext : PushedStackTargetContext := by
  intro B α Γ ty u e s q r ctx pushed context
  obtain ⟨⟨stackCell⟩, ⟨entryCell⟩⟩ := exact_StackPushRead B α Γ ty u e s pushed
  let entry := rawCons ty u
  have arg := makeUnary cellTail cellHead u s entry
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight entryCell)⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight stackCell)⟩
  have scope := makeUnary rawContext (applyUnary cellTail cellHead) ctx s u context arg
  apply compositionValue (applyUnary rawContext (applyUnary cellTail cellHead))
    (fun _ : Fin 1 => .projection 0) ctx ![s,q,r] ![s] scope
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 0 ![s,q,r]

theorem exact_ConcreteInstalledStack : ConcreteInstalledStack := by
  intro S K W A head argument
  obtain ⟨seed, seedFit⟩ := exact_ConcreteRawStackProgram
  obtain ⟨guard, guardFit⟩ := exact_ConcreteStackContextProgram
  let core := stackAddressCore A.least seed guard
  let P := structuralStack A.scalar core head argument
  refine ⟨seed, guard, P, seedFit, guardFit, rfl, rfl, ?_⟩
  intro c
  exact ⟨exact_RawStackDepthRows S K W A P rfl c,
    exact_ConcreteStackBoundaryRows S K W A c core head argument⟩

#print axioms exact_PushedStackTargetContext
#print axioms exact_ConcreteInstalledStack

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackInstalledProofV1
