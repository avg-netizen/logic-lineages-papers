module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualContextRootFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRootFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatRootFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualSelectProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

/-! Frozen target 274b154825cfe101157819f940e4b35ca4dd3ff5b9bcc55e0eb225bb7ef3c42a. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualContextRootFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneSharedExchangeActualContextRootFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelProofV1 (exact_OpenContextTypedMarkFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextRootFuelProofV1 (ContextRootFuelInput.move)
open Paper16AccessibilityMilestoneSharedExchangeContextStatRootFuelProofV1 (exact_OpenContextStatRootFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2 (boundedContextOutput)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
  (boundedContextOutputIntro boundedContextOutputRename)
open Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1 (exact_OpenStatRankLeafThroughHead)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1 (maskedTransparentStatLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2 (transparentStatLeaf)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1 (exact_CoveredMemoWindowReports)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedContextActualSelectProofV1 (exact_OpenActualContextSelectFuel)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1 (exact_OpenStatPhysicalSource)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)

attribute [local irreducible] programGraph typedStrictDualRaw

private theorem keepsLeaf (S : Spine.Signature) (K : List Ty) (V Ann : Program 1)
    (old : Nat → Program 3) (tag : Nat) (notCopy : tag ≠ 3) (notSelect : tag ≠ 2) :
    copyFrontLeaf S K (selectFrontLeaf Ann K (guardedTransparentSelectLeaf V Ann K old)) tag = old tag := by
  simp only [copyFrontLeaf,selectFrontLeaf,guardedTransparentSelectLeaf,if_neg notCopy,if_neg notSelect]

set_option Elab.async false in
set_option maxHeartbeats 950000 in
theorem exact_ActualContextRootFuel : ActualContextRootFuel := by
  intro S K raw F Decl DA R TV HV fallback origin s P Tg base V Va Ann baseM C Q U
    copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old declaration headered B attach
  have mark : leaves 0 = forwardLabelLeaf Va Decl selectOrigin 0 := by
    have a : (0 : Nat) ≠ 5 := by decide
    have b : (0 : Nat) ≠ 4 := by decide
    rw [show leaves 0 = selectOrigin 0 from keepsLeaf S K Va Ann selectOrigin 0 (by decide) (by decide)]
    simp only [selectOrigin,transparentFAbsLeaf,if_neg a,replayLeaf,statRankFrontLeaf,statMarkFrontLeaf,
      statFrontLeaf,transparentStatLeaf,if_neg b,replayBase,forwardLabelLeaf,if_true,if_pos rfl]
  have four : leaves 4 = maskedTransparentStatLeaf S K Va Decl replayBase 4 := by
    simp only [leaves,copyFrontLeaf,selectFrontLeaf,guardedTransparentSelectLeaf,
      if_neg (show (4 : Nat) ≠ 3 by decide),if_neg (show (4 : Nat) ≠ 2 by decide),
      selectOrigin,transparentFAbsLeaf,if_neg (show (4 : Nat) ≠ 5 by decide),
      replayLeaf,maskedTransparentStatLeaf]
  let originStat := transparentStatLeaf S K Va Decl replayBase
  have read := exact_OpenStatRankLeafThroughHead S K Va Ann Decl U originStat
  refine ⟨?_,?_,?_,?_⟩
  · intro α Γ ctx ty q held
    have covered := (exact_OpenJoinedAuxiliaryWindow s base Tg V TV baseM ctx ty q).1 held
    have rawSyntax :=  (exact_CoveredMemoWindowReports C s base Tg Va B α Γ ctx ty q covered.2).2
    exact exact_UnitAuxSyntaxHeaders V TV headered B α Γ q rawSyntax
  · intro α Γ ctx ty q w r n cap bound stamp data packed
    exact exact_OpenContextTypedMarkFuel C s Ann Va Decl Tg Tg U base base selectOrigin leaves mark
      B α Γ ctx ty q w r n cap bound stamp data.oldPositive packed data.targetBound data.withinCap data.funds
  · intro α Γ ctx ty q w r n cap bound flag index domains data packed
    exact exact_OpenActualContextSelectFuel S K F Decl DA R TV HV fallback selectOrigin declaration headered
      B α Γ ctx ty q w r flag index domains n cap bound packed data.source data.oldPositive data.sourceBound
      data.targetBound data.withinCap data.funds
  · intro α Γ ctx ty q w r n cap bound payload index data _ guard held
    let goal := boundedContextOutput raw ctx ty q r bound
    have internal : D B Γ (bit (leafAtAuxiliary (leafAtAuxiliary replayLeaf) 4) ![q,payload,r]) :=
      read B α Γ q payload r held
    refine exact_OpenStatPhysicalSource S K Decl originStat (leafAtAuxiliary replayLeaf)
      rfl B α Γ q payload r goal guard internal ?_
    intro β j Δ f stored stamp bs es g args part kept removed added src dst ks rs ads left right keep
      shape bagsRead bags scan rank
    let moved := ContextRootFuelInput.move data j Δ keep
    let answer := boundedContextOutput raw (ctx.relabel j) (ty.relabel j) (q.relabel j)
      (r.relabel j) (bound.relabel j)
    simp only [goal,boundedContextOutputRename]
    apply exact_OpenContextStatRootFuel S K F Decl DA R TV HV fallback replayBase leaves raw
      headered four B attach β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (payload.relabel j)
      (r.relabel j) f stored stamp bs es g args part kept removed added src dst ks rs ads left right
      (n.relabel j) (cap.relabel j) (bound.relabel j) answer moved.source moved.target shape
      bagsRead bags rank scan moved.sourceBound moved.targetBound moved.withinCap moved.funds
    intro γ k Ω fresh stay good small
    simp only [answer,boundedContextOutputRename]
    exact boundedContextOutputIntro raw ((ctx.relabel j).relabel k) ((ty.relabel j).relabel k)
      ((q.relabel j).relabel k) ((r.relabel j).relabel k) ((bound.relabel j).relabel k) fresh (andI good small)

#print axioms exact_ActualContextRootFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualContextRootFuelProofV1
