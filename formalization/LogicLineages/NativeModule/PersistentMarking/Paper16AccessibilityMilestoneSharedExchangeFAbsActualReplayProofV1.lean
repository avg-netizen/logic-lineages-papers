module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `54b6a183beb005f1cfcdfbdae8602d1335418f91471c41be44aaa39c8ca76288`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel eqn eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleFAbsRawProofV1 (exact_OpenWrappedFAbsLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsActualImageProofV1 (exact_OpenActualFAbsTypedImage)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1 (FAbsPhysicalImage)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalProofV1 (exact_OpenFAbsMatrixPhysicalReplay)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameProofV1 (exact_OpenFAbsSourceFrame)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1 (selectWitnessRename)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveActualWindow (Q : Program 3) (ctx ty raw : OTerm α) (new : OTerm β)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (typed : D B Γ (windowAt Q ctx ty raw)) (changeRaw : D B Δ (eqn (raw.relabel j) new)) :
    D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j) new) := by
  have current : D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j) (raw.relabel j)) := by
    simpa only [windowRename] using renameInto typed j Δ keep
  exact inputsTransport Q (suc z) ![ctx.relabel j,ty.relabel j,raw.relabel j] ![ctx.relabel j,ty.relabel j,new]
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases changeRaw (fun n => Fin.elim0 n))) i) current

private theorem fAbsWitnessRename (j : α → β) :
    (rootWitnessTerm (rawCons (numeral 5) (packedBody [])) : OTerm α).relabel j =
      (rootWitnessTerm (rawCons (numeral 5) (packedBody [])) : OTerm β) := by
  simp only [selectWitnessRename,rawConsRename,numeralRename,packedBody,zRelabel]

set_option maxHeartbeats 430000 in
theorem exact_OpenActualFAbsMatrixReplay : OpenActualFAbsMatrixReplay := by
  intro S K W A F Decl DA R TV HV fallback Qrow leaves origin s P V Va Ann U Tg base baseM C Q front leaf old
    decl headers tagFive rawEq fuel α Γ sourceCtx targetCtx ty arg depth q w r left right B M payload cert accepted argSyntax src dst qQ rQ
  let goal := programGraph A.raw (suc z) ![targetCtx,ty,left,w,right]
  have opened : D B Γ (bit (front 5) ![q,payload,r]) :=
    exact_OpenWrappedFAbsLeaf S K W A C s Va Ann (matrixShiftHit Va) (leafAtAuxiliary leaves)
      base base Tg Va Tg Q Qrow rawEq B α Γ sourceCtx ty q w r accepted cert
  refine exact_OpenFAbsSourceFrame Va (labelFrontLeaf (leafAtAuxiliary leaves)) B α Γ q payload r goal opened ?_
  intro β j Δ f dom cod label bs es liftedBs liftedEs fullEs oldParse parsed joined singleton keep frame
  have atArg : D B Δ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) (arg.relabel j)) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto argSyntax j Δ keep
  have atSrc : D B Δ (matrixColumnReport true M (arg.relabel j) (depth.relabel j) (q.relabel j) (left.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto src j Δ keep
  have atDst : D B Δ (matrixColumnReport true M (arg.relabel j) (depth.relabel j) (r.relabel j) (right.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto dst j Δ keep
  refine exact_OpenFAbsMatrixPhysicalReplay F Decl TV HV B β Δ (arg.relabel j) (depth.relabel j)
    f dom cod label bs es liftedBs liftedEs fullEs oldParse parsed joined singleton
    (q.relabel j) (r.relabel j) (left.relabel j) (right.relabel j) (goal.relabel j) atArg frame atSrc atDst ?_
  intro γ k Θ b e lb le whole old' parsed' joined' stay moved
  let ren := k ∘ j
  have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
  let f' := f.relabel k
  let d' := dom.relabel k
  let c' := cod.relabel k
  let l' := label.relabel k
  let ctx' := targetCtx.relabel ren
  let t' := ty.relabel ren
  let q' := labelOutput f' (rawCons d' c') (suc l') b e
  let r' := fAbsLambdaTerm f' d' c' l' lb whole
  let p' : OTerm γ := rawCons (numeral 5) (packedBody [])
  let w' := rootWitnessTerm p'
  let a := left.relabel ren
  let b' := right.relabel ren
  have sourceEq : D B Θ (eqn a q') := by
    simpa only [a,q',f',d',c',l',ren,Term.relabel_relabel] using moved.source
  have targetEq : D B Θ (eqn b' r') := by
    simpa only [b',r',f',d',c',l',ren,Term.relabel_relabel] using moved.target
  have first : D B Θ (windowAt Q ctx' t' q') := moveActualWindow Q targetCtx ty left q' ren Θ scope qQ sourceEq
  have last : D B Θ (windowAt Q ctx' t' r') := moveActualWindow Q targetCtx ty right r' ren Θ scope rQ targetEq
  have can : FAbsPhysicalImage B Θ f' d' c' l' b e lb le whole old' parsed' joined' (singleton.relabel k) q' r' :=
    ⟨⟨refl _⟩,⟨refl _⟩,moved.sourceParse,moved.shiftBase,moved.shiftExtras,moved.liftedParse,moved.wholeParse,moved.binder,moved.splice⟩
  have typed : D B Θ (programGraph A.raw (suc z) ![ctx',t',q',w',r']) :=
    exact_OpenActualFAbsTypedImage S K W A F Decl DA R TV HV fallback Qrow leaves origin decl headers tagFive rawEq B γ Θ
      ctx' t' f' d' c' l' b e lb le whole old' parsed' joined' (singleton.relabel k) can first last
  have sameWitness : D B Θ (eqn (w.relabel ren) w') := by
    simpa only [eqnRelabel,payload,fAbsWitnessRename,w',p'] using renameInto cert ren Θ scope
  have restored : D B Θ (programGraph A.raw (suc z) ![ctx',t',a,w.relabel ren,b']) :=
    inputsTransport A.raw (suc z) ![ctx',t',q',w',r'] ![ctx',t',a,w.relabel ren,b']
      (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases (sourceEq.map symm)
        (Fin.cases (sameWitness.map symm) (Fin.cases (targetEq.map symm) (fun n => Fin.elim0 n))))) i) typed
  rw [formulaRelabelComposition]
  simpa only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel,ctx',t',a,b',ren] using restored

#print axioms exact_OpenActualFAbsMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayProofV1
