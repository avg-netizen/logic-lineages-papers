module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesProofV1

/-! Use explicit program projection equalities under the original graphs.
Frozen target SHA-256 `74251c2666670d2e97b72562ecd44df8468d0ca6aeae0e64fff14e399404192b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (pushed instantiated)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractProofV1 (exact_AdmittedPushFrameAdapter)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreProofV1 (exact_AdmittedOlderInstance)
open Paper16AccessibilityMilestoneStructuralStackAdmittedCasesProofV1 (exact_AdmittedInstanceErase)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 100000 in
theorem exact_AdmittedPushPrograms : AdmittedPushPrograms := by
  intro S K W A c old new scalar cv least seed samePush sameBound pushCode oldCode newCode inherited
  refine exact_AdmittedPushFrameAdapter S K W A c old new samePush sameBound ?_ ?_ inherited
  · intro α Γ e q r held
    rw [instantiated,newCode] at held
    rw [instantiated,oldCode]
    exact exact_AdmittedInstanceErase scalar least seed (sourceBody A.presentation c) α Γ e q r held
  · intro σ α Γ u e s b pred r pushedHere present prior
    rw [pushed,pushCode] at pushedHere
    rw [instantiated,newCode] at present
    rw [instantiated,oldCode] at prior
    rw [instantiated,newCode]
    exact exact_AdmittedOlderInstance scalar cv least seed (sourceBody A.presentation c)
      α Γ (numeral (typeCode (formulaType σ))) u e s b pred r pushedHere present prior

#print axioms exact_AdmittedPushPrograms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsProofV1
