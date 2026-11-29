module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelProofV1 (exact_FAbsShiftArgsOneReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm FAbsLiteralReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontOpenProofV1 (exact_FAbsClosedFrontOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendProofV1 (exact_FAbsRawAppend)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1 (FAbsPhysicalImage)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1 (fAbsLabelRename fAbsLambdaRename)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceCoordinatesProofV1 (exact_OpenFAbsSourceCoordinates)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem recoverAt (P : Program 1) (R : Program 3) (q w r value raw : OTerm α)
    (held : D B Γ (programGraph (.composition P ![R]) value ![q,w,r]))
    (read : D B Γ (programGraph R raw ![q,w,r])) : D B Γ (unary P value raw) := by
  apply compositionRecover P ![R] value ![q,w,r] ![raw] held
  intro i
  obtain rfl := Fin.eq_zero i
  exact read

private theorem graphMove (P : Program 3) (q w r value : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (old : D B Γ (programGraph P value ![q,w,r])) :
    D B Δ (programGraph P (value.relabel j) ![q.relabel j,w.relabel j,r.relabel j]) := by
  simpa only [programRename,tripleInputsRename] using renameInto old j Δ keep

set_option maxHeartbeats 350000 in
theorem exact_OpenFAbsSourceFrame : OpenFAbsSourceFrame := by
  intro V leaves B α Γ q w r goal held use
  refine exact_FAbsClosedFrontOpen V leaves B α Γ q w r goal held ?_
  intro β j Δ f dom cod label liftedBs fullEs old keep _ literal oldRun _
  let q₁ := q.relabel j
  let w₁ := w.relabel j
  let r₁ := r.relabel j
  refine exact_OpenFAbsSourceCoordinates B β Δ q₁ w₁ r₁ f dom cod label liftedBs fullEs old
    (goal.relabel j) literal oldRun ?_
  intro γ k Θ bs es shifted stay sourceEq baseRead extraRead shiftedRead parsedRead
  let q₂ := q₁.relabel k
  let w₂ := w₁.relabel k
  let r₂ := r₁.relabel k
  let f₂ := f.relabel k
  let d₂ := dom.relabel k
  let c₂ := cod.relabel k
  let l₂ := label.relabel k
  let b₂ := liftedBs.relabel k
  let e₂ := fullEs.relabel k
  let old₂ := old.relabel k
  let m := k ∘ j
  have retained (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep φ mem)
  have srcParse : D B Θ (parserGraph (suc old₂) es) :=
    recoverAt parser (frameSlot 4 0) q₂ w₂ r₂ (suc old₂) es parsedRead extraRead
  have shiftedB : D B Θ (matrixColumnReport false matrixShiftBound (suc z) z bs b₂) :=
    exact_FAbsShiftArgsOneReport B γ Θ bs b₂ (recoverAt shiftArgsOne (frameSlot 3 0) q₂ w₂ r₂ b₂ bs
      (graphMove fAbsBase q₁ w₁ r₁ liftedBs k Θ stay literal.shiftedBase) baseRead)
  have shiftedE : D B Θ (matrixColumnReport false matrixShiftBound (suc z) z es shifted) :=
    exact_FAbsShiftArgsOneReport B γ Θ es shifted
      (recoverAt shiftArgsOne (frameSlot 4 0) q₂ w₂ r₂ shifted es shiftedRead extraRead)
  have dstEq : D B Θ (eqn r₂ (fAbsLambdaTerm f₂ d₂ c₂ l₂ b₂ e₂)) := by
    simpa only [eqnRelabel,fAbsLambdaRename,q₂,w₂,r₂,f₂,d₂,c₂,l₂,b₂,e₂] using renameInto literal.lambda k Θ stay
  rw [formulaRelabelComposition]
  refine exact_FAbsRawAppend B γ Θ q₂ w₂ r₂ d₂ shifted e₂ (goal.relabel m)
    (graphMove fAbsDomain q₁ w₁ r₁ dom k Θ stay literal.domain) shiftedRead
    (graphMove fAbsExtras q₁ w₁ r₁ fullEs k Θ stay literal.appendedExtras)
    (moveBit _ q₁ w₁ r₁ k Θ stay literal.parsedExtras) ?_
  intro δ h Ξ parsed singleton joined more liftedParse fresh splice wholeParse
  let n := h ∘ m
  have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel n ∈ Ξ := by
    simpa only [n,formulaRelabelComposition] using more _ (retained φ mem)
  rw [formulaRelabelComposition]
  apply use δ n Ξ (f₂.relabel h) (d₂.relabel h) (c₂.relabel h) (l₂.relabel h)
    (bs.relabel h) (es.relabel h) (b₂.relabel h) (shifted.relabel h) (e₂.relabel h)
    (old₂.relabel h) parsed joined singleton scope
  constructor
  · simpa only [eqnRelabel,fAbsLabelRename,rawConsRename,sucRelabel,q₁,q₂,f₂,d₂,c₂,l₂,n,m,Term.relabel_relabel]
      using renameInto sourceEq h Ξ more
  · simpa only [eqnRelabel,fAbsLambdaRename,r₁,r₂,n,m,Term.relabel_relabel] using renameInto dstEq h Ξ more
  · simpa only [parserRename,sucRelabel] using renameInto srcParse h Ξ more
  · simpa only [matrixColumnReportRename,sucRelabel,zRelabel] using renameInto shiftedB h Ξ more
  · simpa only [matrixColumnReportRename,sucRelabel,zRelabel] using renameInto shiftedE h Ξ more
  · exact liftedParse
  · exact wholeParse
  · exact fresh
  · exact splice

#print axioms exact_OpenFAbsSourceFrame

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameProofV1
