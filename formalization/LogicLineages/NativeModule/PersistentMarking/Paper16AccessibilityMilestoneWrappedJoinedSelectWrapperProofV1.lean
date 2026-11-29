module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof

/-! Frozen target SHA-256 eb3e13da97abd99c3a73e938907c110499a85564d4c527daeb6b59771ec8361f. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest)
open NumberedWindowInternalSparseRawRunRootTapeProof (rootReports)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (guardLabelRaw rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1 (exact_GuardedHeadRulesForward)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1 (scopedRuleRaw ruleGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1 (exact_SelectRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (otherRoot)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperTargetsV1

attribute [local irreducible] programGraph

theorem exact_SelectWrapperFromPhysicalRoute : SelectWrapperFromPhysicalRoute := by
  intro S K C cv tv i Q L H Qc old B α Γ ctx ty q w r payload flag index domains xs test
    inherited envelope frame packed shape compile
  let G := guardedChildLeast Q L
  let types := K.map encodeTy
  let copyTest := canonicalCopy i G types Qc
  let copy := scopedRuleRaw cv tv L copyTest 3 0 old
  let head := guardedHeadRules cv tv i L G types Qc old
  let four := fourHeadRaw cv tv i L G K H Qc old
  let stat := compiledStat S K C i Q L (statChildPath i cv tv four L) permutation Qc
  let compiledContext : Program 5 := .composition cv ![.projection 0]
  let compiledType : Program 5 := .composition tv ![.projection 1]
  let scope := scopedLabelTest cv tv
  let accepted := programGraph scope (suc z) xs
  apply stationaryCases (show D B Γ (accepted ⊔ accepted.not) from ⟨excludedMiddle _⟩)
  · let Δ := accepted :: Γ
    have active : D B Δ accepted := hyp
    have bits := conjunctionRecover compiledContext compiledType xs active
    have context : D B Δ (programGraph cv (suc z) ![ctx]) := by
      apply compositionRecover cv ![.projection 0] (suc z) xs ![ctx] (andL bits)
      intro j
      obtain rfl := Fin.eq_zero j
      exact projectionValue 0 xs
    have type : D B Δ (programGraph tv (suc z) ![ty]) := by
      apply compositionRecover tv ![.projection 1] (suc z) xs ![ty] (andR bits)
      intro j
      obtain rfl := Fin.eq_zero j
      exact projectionValue 1 xs
    have selected := compile Δ (fun _ found => List.mem_cons_of_mem _ found) context type
    have onRoot : D B Γ (programGraph rootTest (suc z) ![q,w,r]) :=
      inputsTransport rootTest (suc z) ![q,rootWitnessTerm payload,r] ![q,w,r]
        (fun j => Fin.cases ⟨refl q⟩ (Fin.cases (envelope.map symm)
          (Fin.cases ⟨refl r⟩ (fun n => Fin.elim0 n))) j)
        (rootReports (body := B) (Γ := Γ) q payload r).1
    have trigger := exact_RawRootAtFromReports 2 3 B α Γ ctx ty q w r payload onRoot frame shape
    let fields := [flag,index,domains]
    have markOff := otherRoot 0 1 2 (by decide) ctx ty q w r payload fields frame packed
    have lowerOff := otherRoot 1 0 2 (by decide) ctx ty q w r payload fields frame packed
    have copyOff := otherRoot 3 0 2 (by decide) ctx ty q w r payload fields frame packed
    have statOff := otherRoot 4 1 2 (by decide) ctx ty q w r payload fields frame packed
    have headed : D B Δ (programGraph head (suc z) xs) :=
      exact_GuardedHeadRulesForward cv tv i L G types Qc old B α Δ xs (wk inherited)
        (.inl (wk markOff)) (.inl (wk lowerOff)) (.inl (wk copyOff))
    have attached : D B Δ (programGraph four (suc z) xs) :=
      (exact_SelectRawOpen cv tv test head B α Δ xs).2 headed (.inr ⟨wk trigger,selected⟩)
    exact (exact_StatRawOpen cv tv stat four B α Δ xs).2 attached (.inl (wk statOff))
  · let Δ := accepted.not :: Γ
    have zero : D B Δ (programGraph scope z xs) :=
      conjunctionReject compiledContext compiledType xs hyp
    have beforeCopy : D B Δ (programGraph copy (suc z) xs) :=
      zeroBranchIntro scope old (conjunction old (ruleGate L copyTest 3 0)) (suc z) xs zero (wk inherited)
    have beforeHead : D B Δ (programGraph head (suc z) xs) :=
      zeroBranchIntro scope copy (guardLabelRaw i L G types Qc copy) (suc z) xs zero beforeCopy
    have beforeStat : D B Δ (programGraph four (suc z) xs) :=
      zeroBranchIntro scope head (conjunction head (branch (rawRootAt 2 3) (literal 5 1) test))
        (suc z) xs zero beforeHead
    exact zeroBranchIntro scope four (conjunction four (branch (rawRootAt 4 1) (literal 5 1) stat))
      (suc z) xs zero beforeStat

#print axioms exact_SelectWrapperFromPhysicalRoute

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperProofV1
