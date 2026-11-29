module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! The original pushed-bound elimination over abstract stack programs.
Frozen target SHA-256 `898e78823c3c4f2a12f8bf24415181e4ea743c8cc746b034bd8735a9ce624e4d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (pushed instantiated)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (pushedRename instantiatedRename)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractTargetsV1

attribute [local irreducible] programGraph

theorem exact_AdmittedPushFrameAdapter : AdmittedPushFrameAdapter := by
  intro S K W A c old new pushEq boundEq erase restore inherited
    σ ρ σK ρK α Γ u e s b r goal accepted carrier root typed instanceAt newest older
  have oldPush : D A.presentation c Γ (pushed old (formulaType σ) u e s) := by
    simpa only [pushed,pushEq] using accepted
  have oldRoot : D A.presentation c Γ (atom old.bound b) := by
    simpa only [boundEq] using root
  apply inherited σ ρ σK ρK α Γ u e s b r goal oldPush carrier oldRoot typed
    (erase α Γ s b r instanceAt) newest
  intro β j Δ b' keep typedPred oldBound pastType oldInst
  have newPush := renameInto accepted j Δ keep
  rw [pushedRename] at newPush
  have newInst := renameInto instanceAt j Δ keep
  rw [instantiatedRename] at newInst
  have newBound : D A.presentation c Δ (atom new.bound b') := by
    simpa only [boundEq] using oldBound
  exact older β j Δ b' keep typedPred newBound pastType
    (restore σ β Δ (u.relabel j) (e.relabel j) (s.relabel j) (b.relabel j) b' (r.relabel j)
      newPush newInst oldInst)

#print axioms exact_AdmittedPushFrameAdapter

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractProofV1
