module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualRootReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `abaa208bfc61dbf7644f3181dae2d1f9ba6d619abb55bf9a4e53d8a9943774b0`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel eqn eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeBetaActualImageProofV1 (exact_OpenActualBetaTypedImage)
open Paper16AccessibilityMilestoneSharedExchangeBetaActualRootReadProofV1 (exact_OpenActualBetaRootRead betaWitnessRename)
open Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixProofV1 (exact_OpenBetaAuxMatrixCoordinates)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsProofV1 (exact_OpenActualBetaImageRows)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape)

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

private theorem retapeBetaSource (P : Program 5) (ctx ty raw raw' w w' result : OTerm α)
    (left : D B Γ (eqn raw raw')) (sameWitness : D B Γ (eqn w w'))
    (held : D B Γ (programGraph P (suc z) ![ctx,ty,raw,w,result])) :
    D B Γ (programGraph P (suc z) ![ctx,ty,raw',w',result]) :=
  inputsTransport P (suc z) ![ctx,ty,raw,w,result] ![ctx,ty,raw',w',result]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases left
      (Fin.cases sameWitness (Fin.cases ⟨refl result⟩ (fun n => Fin.elim0 n))))) i) held

set_option maxHeartbeats 470000 in
theorem exact_OpenActualBetaMatrixReplay : OpenActualBetaMatrixReplay := by
  intro S K W A F Decl DA R TV HV fallback Qrow leaves s P V Va Ann U Tg base baseM C Q front leaf old
    decl headers rawEq fuel α Γ sourceCtx targetCtx ty outside depth q w r left right B M
    cert accepted outsideOK sourceColumn resultColumn sourceWindow targetWindow
  let goal := programGraph A.raw (suc z) ![targetCtx,ty,left,w,right]
  refine exact_OpenActualBetaRootRead S K W A F Decl DA R TV HV fallback Qrow leaves decl headers rawEq
    B α Γ sourceCtx ty q w r goal cert accepted ?_
  intro β j Δ dom cod inside body keep rawEqQ insideOK oldBeta
  let q₀ := auxiliaryTerm dom cod (lambdaTerm dom body) inside
  have inSrc : D B Δ (matrixColumnReport true M (outside.relabel j) (depth.relabel j) (q.relabel j) (left.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto sourceColumn j Δ keep
  have fromSource : D B Δ (matrixColumnReport true M (outside.relabel j) (depth.relabel j) q₀ (left.relabel j)) :=
    exchangeImageColumnTape true M (outside.relabel j) (depth.relabel j) (q.relabel j) q₀ (left.relabel j) rawEqQ inSrc
  refine exact_OpenBetaAuxMatrixCoordinates M B β Δ (outside.relabel j) (depth.relabel j) dom cod body inside
    (left.relabel j) (goal.relabel j) fromSource ?_
  intro γ k Θ newBody newInside stay bodyMatrix argMatrix sourceEq
  let ren := k ∘ j
  have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
  let ctx := targetCtx.relabel ren
  let t := ty.relabel ren
  let d := dom.relabel k
  let c := cod.relabel k
  let p := auxiliaryTerm d c (lambdaTerm d newBody) newInside
  let r' := right.relabel ren
  let oldR := r.relabel ren
  let a := outside.relabel ren
  let depth' := depth.relabel ren
  let b := inside.relabel k
  let child := body.relabel k
  have shape : D B Θ (eqn (left.relabel ren) p) := by
    simpa only [ren,Term.relabel_relabel,p,d,c] using sourceEq
  have leftQ : D B Θ (windowAt Q ctx t p) :=
    moveActualWindow Q targetCtx ty left p ren Θ scope sourceWindow shape
  have rightQ : D B Θ (windowAt Q ctx t r') :=
    moveActualWindow Q targetCtx ty right r' ren Θ scope targetWindow ⟨refl _⟩
  have outsideAt : D B Θ (unary Va (suc z) a) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto outsideOK ren Θ scope
  have insideAt : D B Θ (unary Va (suc z) b) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto insideOK k Θ stay
  have prior : D B Θ (programGraph U (suc oldR) ![b,child]) := by
    simpa only [programRename,binaryInputsRename,sucRelabel,oldR,ren,Term.relabel_relabel,b,child]
      using renameInto oldBeta k Θ stay
  have mappedAt : D B Θ (matrixColumnReport true M a depth' b newInside) := by
    simpa only [a,depth',ren,Term.relabel_relabel] using argMatrix
  have bodyAt : D B Θ (matrixColumnReport true M a (suc depth') child newBody) := by
    simpa only [a,depth',ren,Term.relabel_relabel] using bodyMatrix
  have dst : D B Θ (matrixColumnReport true M a depth' oldR r') := by
    simpa only [matrixColumnReportRename] using renameInto resultColumn ren Θ scope
  have replay : D B Θ (programGraph U (suc r') ![newInside,newBody]) :=
    exact_OpenActualBetaImageRows S K F Decl DA R TV HV fallback decl headers B γ Θ ctx t d c a depth'
      b child oldR newInside newBody r' outsideAt insideAt prior mappedAt bodyAt dst leftQ
  let wit : OTerm γ := rootWitnessTerm betaPayload
  have wrapped : D B Θ (programGraph A.raw (suc z) ![ctx,t,p,wit,r']) :=
    exact_OpenActualBetaTypedImage S K W A F Decl DA R TV HV fallback Qrow leaves decl headers rawEq
      B γ Θ ctx t d c newInside newBody r' replay leftQ rightQ
  have sameWitness : D B Θ (eqn (w.relabel ren) wit) := by
    simpa only [eqnRelabel,betaWitnessRename,wit] using renameInto cert ren Θ scope
  have actual := retapeBetaSource A.raw ctx t p (left.relabel ren) wit (w.relabel ren) r'
    (shape.map symm) (sameWitness.map symm) wrapped
  rw [formulaRelabelComposition]
  simpa only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel,ctx,t,r'] using actual

#print axioms exact_OpenActualBetaMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayProofV1
