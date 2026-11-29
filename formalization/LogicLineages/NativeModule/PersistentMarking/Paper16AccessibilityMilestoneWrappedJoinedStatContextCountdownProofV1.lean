module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityAddressProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityBinderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowTypeFormulaSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBinderTransportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3

/-! Frozen target SHA-256 56082d0dd68dbbf16cb70304c2a88281db25c1dd341c7a7285b68d885fb2425e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalBinderTransportProof (actualUniversalRenaming)
open SourceComputabilityFormulaSupportProof (allOne)
open ID1Completion.InternalAdditionLawsProof (add impSubst addSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (numeralSubst)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn z suc zRelabel sucRelabel sucSubst bindEmbedding liftBind varBind nextEmbedding nextLift nextTerm)
open ID1Completion.InternalTagArithmeticSupportProof (addZero addSucc congSuc natInduction refl symm trans)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.InternalMultiplicationLawsProof (mulSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (packedFreeTerm consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst packedBodySubst)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalMatchReductionTargets (suppliedEdge)
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseAddressTransitivityAddressProof (combine)
open NumberedWindowInternalSparseAddressTransitivityBinderProof (consume provide suppliedEdgeRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename rawConsRename)
open NumberedWindowTypeFormulaSubstitutionProof (acceptsSubst)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath nonStatRaw)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp mp impI)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownTargetsV1

open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem composeSupplied (cv tv : Program 1) (raw : Program 5) (L : Program 3)
    (a mid b : OTerm α)
    (one : D B Γ (suppliedEdge (addressPositive cv tv raw L) a mid))
    (tail : D B Γ (suppliedEdge (addressPositive cv tv raw L) mid b)) :
    D B Γ (suppliedEdge (addressPositive cv tv raw L) a b) := by
  let R := addressPositive cv tv raw L
  apply consume R a mid _ one
  intro β j Δ left keep first
  rw [suppliedEdgeRename]
  have rest := renameInto tail j Δ keep
  rw [suppliedEdgeRename] at rest
  apply consume R (mid.relabel j) (b.relabel j) _ rest
  intro γ k Ω right stay last
  rw [suppliedEdgeRename]
  have edge := renameInto first k Ω stay
  rw [acceptsRename] at edge
  exact combine cv tv raw L ((a.relabel j).relabel k) (left.relabel k)
    ((mid.relabel j).relabel k) right ((b.relabel j).relabel k) edge last

private theorem baseRow (L path : Program 3) (ctx ty head stored bs es low b : OTerm α)
    (one : ContextLowerInScope B Γ L path ctx ty head stored bs es)
    (last : D B Γ (stampLeast L ctx ty head stored bs es low b)) :
    D B Γ (atStamp L path ctx ty head stored bs es (add low (suc z)) b) := by
  apply atIntro
  intro β j Δ a keep input
  let lo := low.relabel j
  have equal : D B Δ (eqn (add lo (suc z)) (suc lo)) :=
    ⟨ID1Completion.InternalTagArithmeticSupportProof.trans (addSucc lo z) (congSuc (addZero lo))⟩
  have move := moveStamp L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
    (bs.relabel j) (es.relabel j) (add lo (suc z)) (suc lo) a equal
      (by simpa only [lo,addRelabel,sucRelabel,zRelabel] using input)
  have dest := renameInto last j Δ keep
  rw [stampRename] at dest
  exact one β j Δ lo a (b.relabel j) keep move dest

@[reducible] private def PathPrepend (B : Positive (Fin 1)) (path : Program 3) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (src mid dst : OTerm α),
    D B Γ (suppliedEdge path src mid) → D B Γ (suppliedEdge path mid dst) →
    D B Γ (suppliedEdge path src dst)

set_option maxHeartbeats 1000000 in
private theorem succRowCore (L path : Program 3) (ctx ty head stored bs es low b : OTerm α)
    (choose : StampLeastInScope B Γ L ctx ty head stored bs es)
    (one : ContextLowerInScope B Γ L path ctx ty head stored bs es)
    (prependEdge : PathPrepend B path) :
    D B (motive L path ctx ty head stored bs es low b :: Γ.map weaken)
      (successorInstance (motive L path ctx ty head stored bs es low b)) := by
  let j : α → α ⊕ Fin 1 := Sum.inl
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let P := motive L path ctx ty head stored bs es low b
  let Δ := P :: Γ.map weaken
  have here (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  rw [motiveNext]
  apply atIntro
  intro β k Ω a keep input
  let ren := k ∘ j
  let scope := keepTwo here keep
  let c := ctx.relabel ren
  let t := ty.relabel ren
  let f := head.relabel ren
  let stored' := stored.relabel ren
  let bs' := bs.relabel ren
  let es' := es.relabel ren
  let x := addressTerm c t a
  let y := addressTerm c t (b.relabel ren)
  let prev := add (low.relabel ren) (suc (n.relabel k))
  let out := suppliedEdge path x y
  have atPrevious : D B Δ (atStamp L path (ctx.relabel j) (ty.relabel j) (head.relabel j)
      (stored.relabel j) (bs.relabel j) (es.relabel j) (add (low.relabel j) (suc n)) (b.relabel j)) := by
    have original : D B Δ (motive L path ctx ty head stored bs es low b) := hyp
    rw [motiveView] at original
    exact original
  have earlier : D B Ω (atStamp L path c t f stored' bs' es' prev (b.relabel ren)) := by
    have carried := renameInto atPrevious k Ω keep
    rw [atRename,addRelabel,sucRelabel] at carried
    simpa only [ren,c,t,f,stored',bs',es',prev,Term.relabel_relabel] using carried
  have source : D B Ω (stampLeast L c t f stored' bs' es' (suc prev) a) := by
    have eq : D B Ω (eqn (add (low.relabel ren) (suc (suc (n.relabel k)))) (suc prev)) :=
      ⟨addSucc (low.relabel ren) (suc (n.relabel k))⟩
    exact moveStamp L c t f stored' bs' es' _ (suc prev) a eq
      (by simpa only [ren,c,t,f,stored',bs',es',addRelabel,sucRelabel,Term.relabel_relabel] using input)
  simp only [Term.relabel_relabel]
  change D B Ω out
  apply choose β ren Ω prev out scope
  intro γ m Ξ dest stay least
  change D B Ξ ((suppliedEdge path (addressTerm c t a) (addressTerm c t (b.relabel ren))).relabel m)
  rw [suppliedEdgeRename,addressRename,addressRename]
  let complete := m ∘ ren
  let known := keepTwo scope stay
  let next := prev.relabel m
  have first := renameInto source m Ξ stay
  rw [stampRename,sucRelabel] at first
  have oneStep := one γ complete Ξ next (a.relabel m) dest known
    (by simpa only [complete,c,t,f,stored',bs',es',Term.relabel_relabel] using first)
    (by simpa only [complete,Term.relabel_relabel] using least)
  have tail := renameInto earlier m Ξ stay
  rw [atRename] at tail
  have tailPath := atUse L path (c.relabel m) (t.relabel m) (f.relabel m) (stored'.relabel m)
    (bs'.relabel m) (es'.relabel m) next dest ((b.relabel ren).relabel m) tail least
  have oneAligned : D B Ξ (suppliedEdge path
      (addressTerm (c.relabel m) (t.relabel m) (a.relabel m))
      (addressTerm (c.relabel m) (t.relabel m) dest)) := by
    simpa only [c,t,complete,Term.relabel_relabel] using oneStep
  exact prependEdge γ Ξ _ _ _ oneAligned tailPath



set_option maxHeartbeats 1050000 in
theorem exact_OpenStatContextCountdown : OpenStatContextCountdown := by
  intro i cv tv middle selected L B α Γ ctx ty head stored bs es low high a b path choose one lt start finish
  let goal := suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b)
  have base : D B Γ (instantiate (motive L path ctx ty head stored bs es low b) (emb z)) := by
    rw [motiveAt]
    exact baseRow L path ctx ty head stored bs es low b one finish
  obtain ⟨base⟩ := base
  obtain ⟨step⟩ := succRowCore L path ctx ty head stored bs es low b choose one
    (fun β Δ src middleAddress dst left right =>
      composeSupplied cv tv (rawWithTarget i cv tv (nonStatRaw middle) selected) selected
        src middleAddress dst left right)
  let P := motive L path ctx ty head stored bs es low b
  have proved : D B Γ (allOne P) := ⟨natInduction P base step⟩
  apply orderCases Γ low high goal lt
  intro β j Δ gap keep order
  have rows := renameInto proved j Δ keep
  change D B Δ ((allOne (motive L path ctx ty head stored bs es low b)).relabel j) at rows
  rw [actualUniversalRenaming,motiveRename] at rows
  obtain ⟨rows⟩ := rows
  have atGap := Derivation.universalElimination (emb gap) rows
  rw [motiveAt] at atGap
  have got := renameInto start j Δ keep
  rw [stampRename] at got
  have aligned := moveStamp L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
    (bs.relabel j) (es.relabel j) (high.relabel j) (add (low.relabel j) (suc gap))
    (a.relabel j) (order.map symm) got
  change D B Δ ((suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b)).relabel j)
  rw [suppliedEdgeRename,addressRename,addressRename]
  exact atUse L path (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
    (bs.relabel j) (es.relabel j) (add (low.relabel j) (suc gap)) (a.relabel j) (b.relabel j) ⟨atGap⟩ aligned

#print axioms exact_OpenStatContextCountdown

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownProofV1
