module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `0d45a476cc7096dbfe84e66e97537cf5ba173c2cf2cd5e7ec3aa0ce97714327f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalLambdaSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
  (typedParallelBelowRename typedParallelMoveBelow)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelDispatchTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelStepProofV1 (exact_OpenJoinedParallelLambdaStep)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageGraphRename exchangeImagePairEqual)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem positiveRename {β : Type} (L : Program 3) (c t q m : OTerm α) (j : α → β) :
    (programGraph L (suc m) ![c,t,q]).relabel j =
      programGraph L (suc (m.relabel j)) ![c.relabel j,t.relabel j,q.relabel j] := by
  change (observe L c t q (suc m)).relabel j = _
  rw [observeRename,sucRelabel]
  rfl

private theorem moveTriple (P : Program 3) (v ctx ty alt a b : OTerm α)
    (typeEq : D B Γ (eqn ty alt)) (rawEq : D B Γ (eqn a b))
    (report : G B Γ P v ![ctx,ty,a]) : G B Γ P v ![ctx,alt,b] :=
  inputsTransport P v ![ctx,ty,a] ![ctx,alt,b]
    (fun i => Fin.cases ⟨refl ctx⟩
      (Fin.cases typeEq (Fin.cases rawEq (fun k => Fin.elim0 k))) i) report

private theorem moveWindow (Q : Program 3) (ctx ty alt a b : OTerm α)
    (typeEq : D B Γ (eqn ty alt)) (rawEq : D B Γ (eqn a b))
    (report : D B Γ (windowAt Q ctx ty a)) : D B Γ (windowAt Q ctx alt b) :=
  moveTriple Q (suc z) ctx ty alt a b typeEq rawEq report

private theorem lambdaEq (d e a : OTerm α) (same : D B Γ (eqn d e)) :
    D B Γ (eqn (lambdaTerm d a) (lambdaTerm e a)) := by
  have fields := exact_SparseConsCongruence B α Γ d e (rawCons a z) (rawCons a z) same ⟨refl _⟩
  exact exact_SparseConsCongruence B α Γ (numeral 2) (numeral 2)
    (rawCons d (rawCons a z)) (rawCons e (rawCons a z)) ⟨refl _⟩ fields

set_option maxHeartbeats 1000000 in
theorem exact_OpenJoinedParallelLambdaDispatch : OpenJoinedParallelLambdaDispatch := by
  intro rawRefinement S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx ty dom other a b selected prev leftQ rightQ binder relation source
  let Raw := imageExchange Pex true
  let goal := programGraph L (suc selected) ![ctx,ty,lambdaTerm other b]
  have lexical : D B Γ (lexicalReport Pl ctx (lambdaTerm dom a) ty) :=
    exact_CoherentWindowErasure s F Decl DA R HV V TV baseM
      (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers)
      B α Γ ctx ty (lambdaTerm dom a) leftQ
  apply exact_OpenLexicalLambdaSource s F Decl DA R TV HV B α Γ ctx dom a ty goal lexical
  intro β j Δ cod keep typeEq _ _
  let c := ctx.relabel j
  let t := ty.relabel j
  let d := dom.relabel j
  let e := other.relabel j
  let x := a.relabel j
  let y := b.relabel j
  let m := selected.relabel j
  let arr := rawCons d cod
  let f := lambdaTerm d x
  let g := lambdaTerm d y
  let g' := lambdaTerm e y
  have same := renameInto binder j Δ keep
  simp only [eqnRelabel] at same
  have lambdaSame : D B Δ (eqn g g') := lambdaEq d e y same
  have rtype : D B Δ (eqn arr t) := typeEq.map symm
  have rterm : D B Δ (eqn g' g) := lambdaSame.map symm
  have old := renameInto prev j Δ keep
  simp only [typedParallelBelowRename,typedPairRename,lambdaRename] at old
  have smaller := typedParallelMoveBelow Q L Raw (pairTerm f g') (pairTerm f g)
    (exchangeImagePairEqual f g' f g ⟨refl f⟩ rterm) old
  have first := renameInto leftQ j Δ keep
  have second := renameInto rightQ j Δ keep
  simp only [windowRename,lambdaRename] at first second
  have left := moveWindow Q c t arr f f typeEq ⟨refl f⟩ first
  have right := moveWindow Q c t arr g' g typeEq rterm second
  have edge := renameInto relation j Δ keep
  simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at edge
  have before := renameInto source j Δ keep
  simp only [positiveRename,lambdaRename] at before
  have start := moveTriple L (suc m) c t arr f f typeEq ⟨refl f⟩ before
  have after := exact_OpenJoinedParallelLambdaStep rawRefinement S K F Decl DA R TV HV fallback
    decl headers B β Δ c d cod x y m smaller left right edge start
  change D B Δ (goal.relabel j)
  simp only [goal,positiveRename,lambdaRename]
  exact moveTriple L (suc m) c arr t g g' rtype lambdaSame after

#print axioms exact_OpenJoinedParallelLambdaDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelDispatchProofV1
