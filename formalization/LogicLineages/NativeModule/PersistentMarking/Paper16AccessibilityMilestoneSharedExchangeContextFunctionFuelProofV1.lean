module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFunctionFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target 090cf7713d74fcfe15761a38e172815fa0e7fc20a16bae88dcff8e928fc3e743. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFunctionFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (functionWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelProofV1
  (exact_OpenContextSpineField exact_OpenContextSpineBudget exact_OpenContextNodeTagBound)
open Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelProofV1 (exact_OpenContextPackAtBudget)
open Paper16AccessibilityMilestoneSharedExchangeContextFunctionFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildProofV1 (exact_OpenContextWitnessChild)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
  (boundedContextOutput boundedContextResult)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
  (boundedContextBelowRename boundedContextOutputRename boundedContextOutputIntro)
open Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixProofV1 (exact_FunctionFrameImageRaw)
open Paper16AccessibilityMilestoneSharedExchangeFunctionFrameRawProofV1 (exact_OpenFunctionFrameTypedRaw)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1 (exact_CoveredMemoWindowReports)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)

attribute [local irreducible] programGraph

set_option Elab.async false in
set_option maxHeartbeats 850000 in
theorem exact_OpenContextFunctionFuel : OpenContextFunctionFuel := by
  intro s base T V TV baseM leaf other raw B Q old P erase attach α Γ ctx ty q w r n cap bound frame
    qQ rQ incoming physical tick qBound rBound capBound funds below
  let goal := boundedContextOutput raw ctx ty q r bound
  apply exact_OpenFunctionFrameTypedRaw s base T V TV baseM leaf other B α Γ
    ctx ty q w r frame goal incoming physical tick
  intro β j Δ dom cod a arg child b keep shapeL shapeR tyEq wEq childLess aQ bQ argQ childOld
  let c := ctx.relabel j
  let d := ty.relabel j
  let x := q.relabel j
  let y := r.relabel j
  let N := n.relabel j
  let C := cap.relabel j
  let money := bound.relabel j
  let movedGoal := boundedContextOutput raw c d x y money
  let fs := [dom,cod,a,arg]
  let gs := [dom,cod,b,arg]
  have qSmall := renameInto qBound j Δ keep
  have rSmall := renameInto rBound j Δ keep
  have latest := renameInto capBound j Δ keep
  simp only [orderRename,sucRelabel] at qSmall rSmall latest
  have leftGap := exact_OpenContextSpineBudget 6 2 B β Δ fs a x N (by decide) shapeL
    (rightSuccessor _ _ (exact_OpenContextSpineField B β Δ fs a (by simp [fs]))) qSmall
  have rightGap := exact_OpenContextSpineBudget 6 2 B β Δ gs b y N (by decide) shapeR
    (rightSuccessor _ _ (exact_OpenContextSpineField B β Δ gs b (by simp [gs]))) rSmall
  have six := exact_OpenContextNodeTagBound 6 B β Δ fs x N shapeL qSmall
  have five : D B Δ (ltF (numeral 5) (suc (numeral 6))) :=
    rightSuccessor _ _ ⟨equalToNext (refl (numeral 5))⟩
  have tag := weakTrans (numeral 5) (numeral 6) C five (weakTrans (numeral 6) N C six latest)
  have previous := renameInto below j Δ keep
  rw [boundedContextBelowRename] at previous
  have windowQ := renameInto qQ j Δ keep
  have windowR := renameInto rQ j Δ keep
  rw [windowRename] at windowQ windowR
  have paid := renameInto funds j Δ keep
  rw [programRename,binaryInputsRename] at paid
  have observe (term : OTerm β) (h : D B Δ (windowAt Q c d term)) :
      D B Δ (unary (unitAuxSyntax V TV) (suc z) term) :=
    (exact_CoveredMemoWindowReports (measuredStrictCover V TV baseM) s base T (unitAuxSyntax V TV)
      B β Δ c d term ((exact_OpenJoinedAuxiliaryWindow s base T V TV baseM c d term).1 h).2).2
  have sourceSyntax := observe x windowQ
  have targetSyntax := observe y windowR
  have wrappedChild := attach β Δ c (rawCons dom cod) a child b childOld
  simp only [goal,boundedContextOutputRename]
  apply exact_OpenContextWitnessChild 2 Q raw B β Δ c (rawCons dom cod) a child b (w.relabel j)
    a N C movedGoal previous childLess aQ bQ wrappedChild leftGap rightGap leftGap latest
  intro γ k Ω count fuel fresh stay repaired _ space lowerMoney
  have sourceQ := renameInto windowQ k Ω stay
  have targetQ := renameInto windowR k Ω stay
  rw [windowRename] at sourceQ targetQ
  have sx := renameInto sourceSyntax k Ω stay
  have sy := renameInto targetSyntax k Ω stay
  simp only [unaryRename,sucRelabel,zRelabel] at sx sy
  have sL := renameInto shapeL k Ω stay
  have sR := renameInto shapeR k Ω stay
  have types := renameInto tyEq k Ω stay
  simp only [eqnRelabel,NumberedWindowInternalSparseRawFunctionFrameTargets.auxiliaryTerm,
    rawConsRename,numeralRename,zRelabel] at sL sR
  rw [eqnRelabel] at types
  have childRaw : D B Ω (programGraph raw (suc z)
      ![c.relabel k,rawCons (dom.relabel k) (cod.relabel k),a.relabel k,fresh,b.relabel k]) := by
    simpa only [rawConsRename,boundedContextResult] using andL repaired
  have childOld := erase γ Ω (c.relabel k) (rawCons (dom.relabel k) (cod.relabel k))
    (a.relabel k) fresh (b.relabel k) childRaw
  let witness := functionWitnessTerm fresh
  have parent := exact_FunctionFrameImageRaw s base T V TV baseM leaf other B γ Ω
    (c.relabel k) (d.relabel k) (dom.relabel k) (cod.relabel k) (a.relabel k) fresh (b.relabel k)
    (arg.relabel k) (x.relabel k) (y.relabel k) types sL sR sourceQ targetQ sx sy childOld
  have actual := attach γ Ω (c.relabel k) (d.relabel k) (x.relabel k) witness (y.relabel k) parent
  have upper := renameInto paid k Ω stay
  rw [programRename,binaryInputsRename] at upper
  have tag' := renameInto tag k Ω stay
  simp only [orderRename,sucRelabel,numeralRename] at tag'
  have fit : D B Ω (ltF fresh (suc fuel)) := andR repaired
  have small : D B Ω (ltF witness (suc (money.relabel k))) :=
    exact_OpenContextPackAtBudget B γ Ω [fresh] (numeral 5) count (N.relabel k) (C.relabel k) fuel
      (money.relabel k) lowerMoney upper space tag' (by
        intro t mem
        have same := List.mem_singleton.mp mem
        subst t
        exact fit)
  simp only [movedGoal,boundedContextOutputRename]
  exact boundedContextOutputIntro raw (c.relabel k) (d.relabel k) (x.relabel k) (y.relabel k)
    (money.relabel k) witness (andI actual small)

#print axioms exact_OpenContextFunctionFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFunctionFuelProofV1
