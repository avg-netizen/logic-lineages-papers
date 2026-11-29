module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextReinstallationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTuplePresentationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTupleReportProof
import LogicLineages.PersistentMarking.NumberedWindowGuardedGraphChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedObjectChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeAlignmentChecks

/-! Numeric preservation and original source-body rebuilding with the actual
typed context guard. Frozen target SHA-256
`2ae5fad83b1ed863ae36346ca99e45ab870619ecb6246af52031cb33f5bf467b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextReinstallationProofV2

open NumberedWindowFormulaCalibrationTargets (Evaluates)
open NumberedWindowPresentationCheckers (checks)
open NumberedWindowGuardedGraphTargets (InputGuards)
open NumberedWindowGuardedGraphChecks (exact_GuardRules)
open NumberedWindowInternalPresentationTargets (data)
open NumberedWindowInternalProbeTargets (TypedProbeTotal)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH chosenA)
open NumberedWindowInternalFreshProbeParsedTypedObjectChecks (exact_SameParsedTypedProbeTotal)
open NumberedWindowInternalFreshProbeAlignmentChecks (exact_GivenFreshAlignmentAndCarriers)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseAddressPositiveNumericChecks (exact_AddressPositiveComposition)
open NumberedWindowInternalAtomicRefinementReinstallTargets (TupleAt)
open NumberedWindowInternalSparseTuple (CallbacksAt)
open NumberedWindowInternalSparseTuplePresentationProof (rebuild)
open NumberedWindowInternalSparseTupleReportProof (installed)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1 (exact_TypedContextGuardCalibrated)
open Paper16AccessibilityMilestoneStructuralStackContextReinstallationTargetsV2

theorem exact_ReinstallContextGuard : ReinstallContextGuard := by
  intro entries s W valid i j cv target tv d p₀ raw least v old contextFit
  let R := addressPositive target tv raw least
  let S := data i j R d
  obtain ⟨oldTuple,guardEq,oldCallbacks,_⟩ := old
  obtain ⟨oldValues,_,_,inputCal,unique,_,aCal,hCal,_,openShape,_⟩ := oldTuple
  obtain ⟨_,typeFit,rawFit,leastFit,advanceFit,fuelFit,positiveFit⟩ := oldCallbacks
  have addressValue := exact_AddressPositiveComposition entries s target tv raw least contextFit typeFit positiveFit
  have branchValues : Evaluates (checks entries s) i j R d :=
    ⟨oldValues.1,oldValues.2.1,addressValue,oldValues.2.2.2⟩
  obtain ⟨values,meaning,rules⟩ := rebuild entries s i j R d branchValues
  have guards : InputGuards i j R d v.applicationGuard := by
    rw [guardEq]
    exact (exact_GuardRules i j R d p₀).1
  have total (c : Nat) : TypedProbeTotal S v.applicationGuard (chosenH v W) (chosenA v) c :=
    exact_SameParsedTypedProbeTotal v W valid.2.1 S c
  have newTuple : TupleAt entries s W i j R d v :=
    ⟨values,meaning,rules,inputCal,unique,guards,aCal,hCal,total,openShape,
      fun c => exact_GivenFreshAlignmentAndCarriers i j R d v.applicationGuard
        (chosenH v W) (chosenA v) c guards (total c)⟩
  have callbacks : CallbacksAt entries s target tv raw least :=
    ⟨contextFit,typeFit,rawFit,leastFit,advanceFit,fuelFit,positiveFit⟩
  exact ⟨newTuple,guardEq,callbacks,installed i j target tv d raw least⟩

theorem exact_ReinstallTypedContextGuard : ReinstallTypedContextGuard := by
  intro entries s W valid i j cv tv d p₀ raw least v actual
  exact exact_ReinstallContextGuard entries s W valid i j cv (typedContextGuard tv) tv d p₀ raw least v actual
    (exact_TypedContextGuardCalibrated tv actual.2.2.1.2.1)

#print axioms exact_ReinstallContextGuard
#print axioms exact_ReinstallTypedContextGuard

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextReinstallationProofV2

