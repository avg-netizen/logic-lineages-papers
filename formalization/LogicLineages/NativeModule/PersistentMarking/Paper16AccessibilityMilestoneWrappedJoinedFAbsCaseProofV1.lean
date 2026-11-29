module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3

/-! Frozen target SHA-256 1ba2b90c2b54ab01a256435b1b848f4dddaac3576e02206548a897b111756afe. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1 (renameReports renameFacts)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (SourceFacts)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (computableRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (computableOn)
open Paper16AccessibilityMilestoneTypedRowsProofV2 (exact_LambdaFactFromReducts)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)

theorem exact_FAbsCaseFromGeometry : FAbsCaseFromGeometry := by
  intro S K W A L₀ U c P Qc Va ground joined reducts openGeometry getInstances
    τ listed α Γ ctx ty q w r src dst edge source root
  let goal := computableOn A τ (addressTerm ctx ty dst)
  apply openGeometry τ α Γ ctx ty q w r src dst goal edge root
  intro β j Δ f dom cod label bs es raisedBs raisedEs fullEs oldParse lifted whole binder keep geometry
  let a := addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j)
  have reports := renameReports edge j Δ keep
  have facts : SourceFacts A c P Qc τ Δ (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j)) := by
    simpa only [addressRename] using renameFacts source j Δ keep
  simp only [goal,computableOn,computableRename,addressRename]
  cases τ with
  | ground =>
      exact (ground β Δ a reports.targetCarrier reports.targetType geometry.nonNeutral).map Derivation.explosion
  | arrow σ ρ =>
      have instances := getInstances σ ρ listed β Δ (ctx.relabel j) (ty.relabel j)
        (q.relabel j) (w.relabel j) (r.relabel j) (src.relabel j) (dst.relabel j)
        f dom cod label bs es raisedBs raisedEs fullEs oldParse lifted whole binder reports facts geometry
      exact exact_LambdaFactFromReducts S K W A L₀ U c joined reducts (formulaType σ) (formulaType ρ)
        β Δ a reports.targetCarrier reports.targetType geometry.nonNeutral instances

#print axioms exact_FAbsCaseFromGeometry

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseProofV1
