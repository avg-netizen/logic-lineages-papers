module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof

/-! Frozen target SHA-256 `62993b79eebf28aec503b0cb43dc1d91e4a630ee84b9f4ce16e0a0ac50fc00ef`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalControlGraphSupportProof (compositionValue outputTransport valueUnique headTransport)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorZero predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc sucNeZeroApply cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindEmbedding varBind z suc eqn eqnRelabel sucRelabel zRelabel sucSubst zSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress alignSource renameAddress)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1 (exact_ConstructorChildAddressCases)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadReadTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (argsGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextPush)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andR hyp wk mp impI)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def parserRow (A : Program 1) (raw : OTerm α) : Formula α :=
  (unary A (suc z) raw).imp (unary parser z raw).not

private def parserMotive (A : Program 1) : Formula (α ⊕ Fin 1) :=
  parserRow A (.var (.inr 0))

private theorem rowRename {β : Type} (A : Program 1) (raw : OTerm α) (j : α → β) :
    (parserRow A raw).relabel j = parserRow A (raw.relabel j) := by
  change ((unary A (suc z) raw).relabel j).imp
    ((unary parser z raw).relabel j).not = _
  simp only [parserRow,unaryRename,sucRelabel,zRelabel]

private theorem rowSubst {β : Type} (A : Program 1) (raw : OTerm α) (σ : α → OTerm β) :
    (parserRow A raw).subst (fun x => emb (σ x)) = parserRow A (raw.subst σ) := by
  change (((unary A (suc z) raw).imp ((unary parser z raw).imp ⊥)).subst
    (fun x => emb (σ x))) = _
  simp only [impSubst,unarySubst,sucSubst,zSubst,parserRow] <;> rfl

private theorem rowAt (A : Program 1) (raw : OTerm α) :
    instantiate (parserMotive A) (emb raw) = parserRow A raw := by
  rw [parserMotive,instantiate,bindEmbedding,rowSubst,varBind]

private theorem liftMotive (A : Program 1) :
    lift (parserMotive (α := α) A) = parserMotive (α := α ⊕ Fin 1) A := by
  unfold lift parserMotive
  rw [rowRename]
  rfl

private theorem pastAt (A : Program 1) (raw tail : OTerm α)
    (before : D B Γ (below (parserMotive A) raw)) (smaller : D B Γ (ltF tail raw)) :
    D B Γ (parserRow A tail) := by
  obtain ⟨all⟩ := before
  have rule := Derivation.universalElimination (emb tail) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (parserMotive A)) (emb tail)) at rule
  rw [belowElimSyntax,rowAt] at rule
  exact mp ⟨rule⟩ smaller

private theorem contradictionOfParse (raw scratch : OTerm α)
    (yes : D B Γ (parserGraph (suc scratch) raw)) (no : D B Γ (parserGraph z raw)) :
    D B Γ (⊥ : Formula α) :=
  (valueUnique parser (suc scratch) z ![raw] yes no).map sucNeZeroApply

private theorem parserStep (Ann TV HV Arrow : Program 1) (raw : OTerm α)
    (before : D B Γ (below (parserMotive (argsGuard Ann TV HV Arrow)) raw)) :
    D B Γ (parserRow (argsGuard Ann TV HV Arrow) raw) := by
  let A := argsGuard Ann TV HV Arrow
  let good := unary A (suc z) raw
  let empty := parserGraph z raw
  let Δ := empty :: good :: Γ
  have valid : D B Δ good := wk hyp
  have zero : D B Δ empty := hyp
  refine impI (impI ?_)
  apply exact_GuardArgumentCases Ann TV HV Arrow B α Δ raw (⊥ : Formula α) valid
  · have same : D B (eqn raw z :: Δ) (eqn raw z) := hyp
    exact contradictionOfParse z z exact_OriginalSparseParserNil (moveUnary parser z raw z same (wk zero))
  · intro β j Θ head tail keep equation steps
    let q := raw.relabel j
    have prior := renameInto (wk (wk before) : D B Δ (below (parserMotive A) raw)) j Θ keep
    simp only [belowRename,parserMotive,rowRename] at prior
    have bound := (exact_OpenRawConsBounds B β Θ head tail).2
    have smaller : D B Θ (ltF tail q) := by
      obtain ⟨eq⟩ := equation
      exact bound.map (orderRight tail (symm eq))
    have induction := pastAt A q tail prior smaller
    have tailValid : D B Θ (unary A (suc z) tail) := andR steps
    have nonzero : D B Θ ((parserGraph z tail).not) := mp induction tailValid
    apply optionGraphCases parser ![tail] (⊥ : Formula β)
    · intro γ k Ξ stay absent
      rw [inputsRename] at absent
      have denial := renameInto nonzero k Ξ stay
      change D B Ξ (((parserGraph z tail).relabel k).not) at denial
      rw [parserRename,zRelabel] at denial
      exact mp denial absent
    · intro γ k Ξ parsed stay found
      rw [inputsRename] at found
      apply exact_ParsedContextPush B γ Ξ (head.relabel k) (tail.relabel k) parsed (⊥ : Formula γ) found
      intro δ l Ω full retain built
      let h := (l ∘ k) ∘ j
      have hold (p : Formula α) (mem : p ∈ Δ) : p.relabel h ∈ Ω := by
        simp only [h,← formulaRelabelComposition]
        exact retain _ (stay _ (keep p mem))
      have stopped := renameInto zero h Ω hold
      simp only [empty,parserRename,zRelabel] at stopped
      have eq := renameInto equation (l ∘ k) Ω (fun p hp => by
        rw [← formulaRelabelComposition]
        exact retain _ (stay p hp))
      have atRaw : D B Ω
          (eqn (raw.relabel h) (rawCons ((head.relabel k).relabel l) ((tail.relabel k).relabel l))) := by
        simpa only [h,eqnRelabel,Term.relabel_relabel,
          NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename] using eq
      exact contradictionOfParse _ full (moveUnary parser (suc full) _ _ (atRaw.map symm) built) stopped

set_option maxHeartbeats 850000 in
theorem exact_GuardedArgsParserPresent : GuardedArgsParserPresent := by
  intro Ann TV HV Arrow B α Γ raw valid
  let A := argsGuard Ann TV HV Arrow
  let θ := parserMotive (α := α) A
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have step : D B (below (lift θ) key :: Γ.map weaken) θ := by
    change D B (below (lift (parserMotive A)) key :: Γ.map weaken) (parserRow A key)
    rw [liftMotive]
    exact parserStep Ann TV HV Arrow key hyp
  obtain ⟨rows⟩ := strongInduction θ step
  have chosen := Derivation.universalElimination (emb raw) rows
  change Derivation B Γ (instantiate (parserMotive A) (emb raw)) at chosen
  rw [rowAt] at chosen
  exact mp ⟨chosen⟩ valid

private theorem parsedOutput (raw observed value : OTerm α)
    (parsed : D B Γ (parserGraph observed raw))
    (read : D B Γ (unary predecessor value observed)) : D B Γ (unary parsedPayload value raw) := by
  apply compositionValue predecessor ![parser] value ![raw] ![observed] read
  intro i
  obtain rfl := Fin.eq_zero i
  exact parsed

theorem exact_ParsedPayloadMember : ParsedPayloadMember := by
  intro B α Γ raw code key goal observed present use
  apply optionGraphCases parser ![raw] goal
  · intro β j Δ keep absent
    rw [inputsRename] at absent
    have report := renameInto observed j Δ keep
    have member := renameInto present j Δ keep
    simp only [unaryRename] at report
    rw [graphRename] at member
    have same := valueUnique parsedPayload (code.relabel j) z ![raw.relabel j] report
      (parsedOutput (raw.relabel j) z z absent predecessorZero)
    have nil : D B Δ (memberGraph z (key.relabel j)) :=
      headTransport scratchMember (suc z) (code.relabel j) z ![key.relabel j] same member
    exact (exact_NoScratchNilMember (key.relabel j) nil).map Derivation.explosion
  · intro β j Δ output keep read
    rw [inputsRename] at read
    have report := renameInto observed j Δ keep
    simp only [unaryRename] at report
    have same := valueUnique parsedPayload output (code.relabel j) ![raw.relabel j]
      (parsedOutput (raw.relabel j) (suc output) output read (predecessorSuccessor output)) report
    exact use β j Δ keep (outputTransport parser (suc output) (suc (code.relabel j))
      ![raw.relabel j] (same.map congSuc) read)

theorem exact_SelectedChildFromAddress : SelectedChildFromAddress := by
  intro L types B α Γ ctx seed a aC aT aR goal addr chosen use
  let pred := pairTerm (numeral 3) (packedBody [aC,aT,aR])
  have addrEq : D B Γ (eqn a (suc pred)) :=
    rebuildAddress a aC aT aR aC aT aR addr ⟨refl aC⟩ ⟨refl aT⟩ ⟨refl aR⟩
  have positive := outputTransport (childAddress L types) a (suc pred) ![ctx,seed] addrEq chosen
  apply exact_ConstructorChildAddressCases L types B α Γ ctx seed pred goal positive
  intro β j Δ ty selected _ keep result emitted
  have prior := renameInto addrEq j Δ keep
  simp only [eqnRelabel,sucRelabel] at prior
  have read := renameInto addr j Δ keep
  rw [addressReportRename] at read
  have same := alignSource (a.relabel j) (ctx.relabel j) (numeral ty) selected
    (aC.relabel j) (aT.relabel j) (aR.relabel j)
    ⟨trans (Classical.choice prior) (Classical.choice emitted)⟩ read
  have retape := inputsTransport L (suc selected)
    ![ctx.relabel j,numeral ty,seed.relabel j] ![ctx.relabel j,aT.relabel j,seed.relabel j]
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases (same.2.1.map symm) (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))) i) result
  exact use β j Δ keep same.1 (outputTransport L (suc selected) (suc (aR.relabel j))
    ![ctx.relabel j,aT.relabel j,seed.relabel j] (same.2.2.map (fun eq => congSuc (symm eq))) retape)

#print axioms exact_GuardedArgsParserPresent
#print axioms exact_ParsedPayloadMember
#print axioms exact_SelectedChildFromAddress

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1
