module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAuxiliaryParallelDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelAuxiliaryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `c86d56b3dfea574103c3bdaadc5f3f774332ac4c5b4c8cfd48522718b7c75ec9`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAuxiliaryParallelDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1 (exact_OpenLexicalAuxiliarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
  (typedParallelBelowRename typedParallelMoveBelow)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeAuxiliaryParallelDispatchTargetsV1
open Paper16AccessibilityMilestoneCommonTupleTypedParallelAuxiliaryProofV1 (exact_OpenJoinedParallelAuxiliaryStep)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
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

private theorem auxiliaryEq (d e c c' f a : OTerm α)
    (sameDom : D B Γ (eqn d e)) (sameCod : D B Γ (eqn c c')) :
    D B Γ (eqn (auxiliaryTerm d c f a) (auxiliaryTerm e c' f a)) := by
  let args := rawCons f (rawCons a z)
  have inner := exact_SparseConsCongruence B α Γ c c' args args sameCod ⟨refl args⟩
  have fields := exact_SparseConsCongruence B α Γ d e (rawCons c args) (rawCons c' args) sameDom inner
  exact exact_SparseConsCongruence B α Γ (numeral 6) (numeral 6)
    (rawCons d (rawCons c args)) (rawCons e (rawCons c' args)) ⟨refl _⟩ fields

set_option maxHeartbeats 1000000 in
theorem exact_OpenJoinedParallelAuxiliaryDispatch : OpenJoinedParallelAuxiliaryDispatch := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx ty dom cod dom' cod' f a g b selected prev leftQ rightQ domEq codEq funR argR source
  let Raw := imageExchange Pex true
  let goal := programGraph L (suc selected) ![ctx,ty,auxiliaryTerm dom' cod' g b]
  have lexical : D B Γ (lexicalReport Pl ctx (auxiliaryTerm dom cod f a) ty) :=
    exact_CoherentWindowErasure s F Decl DA R HV V TV baseM
      (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers)
      B α Γ ctx ty (auxiliaryTerm dom cod f a) leftQ
  apply exact_OpenLexicalAuxiliarySource s F Decl DA R TV HV B α Γ ctx dom cod f a ty goal lexical
  intro β j Δ keep typeEq _ _ _ _
  let c := ctx.relabel j
  let t := ty.relabel j
  let d := dom.relabel j
  let e := cod.relabel j
  let d' := dom'.relabel j
  let e' := cod'.relabel j
  let f' := f.relabel j
  let a' := a.relabel j
  let g' := g.relabel j
  let b' := b.relabel j
  let m := selected.relabel j
  let leftRaw := auxiliaryTerm d e f' a'
  let rightRaw := auxiliaryTerm d e g' b'
  let originalRight := auxiliaryTerm d' e' g' b'
  have dm := renameInto domEq j Δ keep
  have cd := renameInto codEq j Δ keep
  simp only [eqnRelabel] at dm cd
  have same := auxiliaryEq d d' e e' g' b' dm cd
  have rtype : D B Δ (eqn e t) := typeEq.map symm
  have rterm : D B Δ (eqn originalRight rightRaw) := same.map symm
  have old := renameInto prev j Δ keep
  simp only [typedParallelBelowRename,typedPairRename,auxiliaryRename] at old
  have smaller := typedParallelMoveBelow Q L Raw (pairTerm leftRaw originalRight) (pairTerm leftRaw rightRaw)
    (exchangeImagePairEqual leftRaw originalRight leftRaw rightRaw ⟨refl leftRaw⟩ rterm) old
  have first := renameInto leftQ j Δ keep
  have second := renameInto rightQ j Δ keep
  simp only [windowRename,auxiliaryRename] at first second
  have left := moveWindow Q c t e leftRaw leftRaw typeEq ⟨refl leftRaw⟩ first
  have right := moveWindow Q c t e originalRight rightRaw typeEq rterm second
  have rf := renameInto funR j Δ keep
  have ra := renameInto argR j Δ keep
  simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at rf ra
  have before := renameInto source j Δ keep
  simp only [positiveRename,auxiliaryRename] at before
  have start := moveTriple L (suc m) c t e leftRaw leftRaw typeEq ⟨refl leftRaw⟩ before
  have after := exact_OpenJoinedParallelAuxiliaryStep s Pex base (finiteTypeProgram s TV) V TV fallback
    B β Δ c d e f' a' g' b' m smaller left right rf ra start
  change D B Δ (goal.relabel j)
  simp only [goal,positiveRename,auxiliaryRename]
  exact moveTriple L (suc m) c e t rightRaw originalRight rtype same after

#print axioms exact_OpenJoinedParallelAuxiliaryDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAuxiliaryParallelDispatchProofV1
