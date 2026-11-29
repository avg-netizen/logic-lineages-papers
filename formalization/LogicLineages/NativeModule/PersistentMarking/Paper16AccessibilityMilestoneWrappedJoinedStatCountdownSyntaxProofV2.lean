module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2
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


/-! Frozen target SHA-256 00fad05714f39b377ca2d36e8a9ed53416674efd7a1fbe1d070050626a7322d0. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV2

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


attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem stampSubst {β : Type} (L : Program 3) (ctx ty head stored bs es stamp a : OTerm α)
    (ts : α → OTerm β) :
    (stampLeast L ctx ty head stored bs es stamp a).subst (fun p => emb (ts p)) =
      stampLeast L (ctx.subst ts) (ty.subst ts) (head.subst ts) (stored.subst ts)
        (bs.subst ts) (es.subst ts) (stamp.subst ts) (a.subst ts) := by
  have tape {γ : Type} (c t q : OTerm γ) :
      (![c,t,q] : Fin 3 → OTerm γ) = Fin.cons c (Fin.cons t (Fin.cons q Fin.elim0)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
  simp only [stampLeast,tape,programSubst,consTermSubst,emptySubst,sucSubst,labelOutput,rawConsSubst,
    packedBodySubst,numeralSubst,List.map_cons,List.map_nil]

theorem stampRename {β : Type} (L : Program 3) (ctx ty head stored bs es stamp a : OTerm α)
    (j : α → β) : (stampLeast L ctx ty head stored bs es stamp a).relabel j =
      stampLeast L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
        (bs.relabel j) (es.relabel j) (stamp.relabel j) (a.relabel j) := by
  simp only [stampLeast,programRename,tripleInputsRename,sucRelabel,
    labelOutput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

private theorem addressSubst {β : Type} (ctx ty a : OTerm α) (ts : α → OTerm β) :
    (addressTerm ctx ty a).subst ts = addressTerm (ctx.subst ts) (ty.subst ts) (a.subst ts) := by
  simp only [addressTerm,packedFreeTerm,consTerm,pairTerm,addSubst,mulSubst,sucSubst,
    ID1Completion.InternalTagArithmeticSyntaxProof.zSubst,numeralSubst]

theorem addressRename {β : Type} (ctx ty a : OTerm α) (j : α → β) :
    (addressTerm ctx ty a).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j) := by
  simp only [addressTerm,packedFreeTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

private theorem edgeSubst {β : Type} (path : Program 3) (a b : OTerm α) (ts : α → OTerm β) :
    (suppliedEdge path a b).subst (fun p => emb (ts p)) =
      suppliedEdge path (a.subst ts) (b.subst ts) := by
  unfold suppliedEdge
  rw [existsSubst,liftedEmbedding,acceptsSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

@[reducible] def row {α : Type} (L path : Program 3)
    (ctx ty head stored bs es hi a b : OTerm α) : Formula α :=
  (stampLeast L ctx ty head stored bs es hi a).imp (suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b))

@[reducible] def rowBody {α : Type} (L path : Program 3)
    (ctx ty head stored bs es hi b : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  row L path (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
    (bs.relabel j) (es.relabel j) (hi.relabel j) (.var (.inr 0)) (b.relabel j)

@[reducible] def atStamp {α : Type} (L path : Program 3)
    (ctx ty head stored bs es hi b : OTerm α) : Formula α :=
  allBlock (rowBody L path ctx ty head stored bs es hi b)

@[reducible] def motive {α : Type} (L path : Program 3)
    (ctx ty head stored bs es low b : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  atStamp L path (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
    (bs.relabel j) (es.relabel j) (add (low.relabel j) (suc (.var (.inr 0)))) (b.relabel j)

theorem motiveView (L path : Program 3) (ctx ty head stored bs es low b : OTerm α) :
    motive L path ctx ty head stored bs es low b =
      atStamp L path (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (head.relabel Sum.inl)
        (stored.relabel Sum.inl) (bs.relabel Sum.inl) (es.relabel Sum.inl)
        (add (low.relabel Sum.inl) (suc (.var (.inr 0)))) (b.relabel Sum.inl) := rfl

private theorem rowSubst {β : Type} (L path : Program 3) (ctx ty head stored bs es hi a b : OTerm α)
    (ts : α → OTerm β) : (row L path ctx ty head stored bs es hi a b).subst (fun p => emb (ts p)) =
      row L path (ctx.subst ts) (ty.subst ts) (head.subst ts) (stored.subst ts)
        (bs.subst ts) (es.subst ts) (hi.subst ts) (a.subst ts) (b.subst ts) := by
  simp only [row,impSubst,stampSubst,edgeSubst,addressSubst]

private theorem atSubst {β : Type} (L path : Program 3) (ctx ty head stored bs es hi b : OTerm α)
    (ts : α → OTerm β) : (atStamp L path ctx ty head stored bs es hi b).subst (fun p => emb (ts p)) =
      atStamp L path (ctx.subst ts) (ty.subst ts) (head.subst ts) (stored.subst ts)
        (bs.subst ts) (es.subst ts) (hi.subst ts) (b.subst ts) := by
  unfold atStamp
  rw [allBlockSubst,liftedEmbedding]
  simp only [rowBody,rowSubst,liftSubst,Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (L path : Program 3) (ctx ty head stored bs es hi b : OTerm α)
    (j : α → β) : (atStamp L path ctx ty head stored bs es hi b).relabel j =
      atStamp L path (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
        (bs.relabel j) (es.relabel j) (hi.relabel j) (b.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (atStamp L path ctx ty head stored bs es hi b).subst (fun p => emb (.var (j p))) = _
  simp only [atSubst,← termRelabelAsSubst]

theorem motiveAt (L path : Program 3) (ctx ty head stored bs es low b d : OTerm α) :
    instantiate (motive L path ctx ty head stored bs es low b) (emb d) =
      atStamp L path ctx ty head stored bs es (add low (suc d)) b := by
  rw [instantiate,bindEmbedding,motive,atSubst]
  simp only [addSubst,sucSubst,liftBind,varBind]

theorem motiveNext (L path : Program 3) (ctx ty head stored bs es low b : OTerm α) :
    successorInstance (motive L path ctx ty head stored bs es low b) =
      atStamp L path (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (head.relabel Sum.inl)
        (stored.relabel Sum.inl) (bs.relabel Sum.inl) (es.relabel Sum.inl)
        (add (low.relabel Sum.inl) (suc (suc (.var (.inr 0))))) (b.relabel Sum.inl) := by
  rw [successorInstance,nextEmbedding,motive,atSubst]
  simp only [addSubst,sucSubst,nextTerm,nextLift,Term.subst,Sum.elim_inr]

theorem motiveRename {β : Type} (L path : Program 3) (ctx ty head stored bs es low b : OTerm α)
    (j : α → β) :
    (motive L path ctx ty head stored bs es low b).relabel (Sum.map j id) =
      motive L path (ctx.relabel j) (ty.relabel j) (head.relabel j)
        (stored.relabel j) (bs.relabel j) (es.relabel j) (low.relabel j) (b.relabel j) := by
  unfold motive
  rw [atRename]
  simp only [addRelabel,sucRelabel,Term.relabel_relabel,Term.relabel] <;> rfl

theorem atUse (L path : Program 3) (ctx ty head stored bs es hi a b : OTerm α)
    (law : D B Γ (atStamp L path ctx ty head stored bs es hi b))
    (input : D B Γ (stampLeast L ctx ty head stored bs es hi a)) :
    D B Γ (suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b)) := by
  let values : Fin 1 → OTerm α := fun _ => a
  obtain ⟨d⟩ := elimination B α 1 Γ (rowBody L path ctx ty head stored bs es hi b) (fun i => emb (values i)) law
  rw [bindEmbedding] at d
  have view : D B Γ (row L path ctx ty head stored bs es hi a b) := by
    simpa only [rowBody,rowSubst,liftBind,varBind] using (show D B Γ _ from ⟨d⟩)
  exact mp view input

theorem atIntro (L path : Program 3) (ctx ty head stored bs es hi b : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (stampLeast L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
        (bs.relabel j) (es.relabel j) (hi.relabel j) a) →
      D B Δ (suppliedEdge path (addressTerm (ctx.relabel j) (ty.relabel j) a)
        (addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j)))) :
    D B Γ (atStamp L path ctx ty head stored bs es hi b) := by
  apply introduction B α 1 Γ (rowBody L path ctx ty head stored bs es hi b)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let F := stampLeast L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
    (bs.relabel j) (es.relabel j) (hi.relabel j) a
  let Δ := F :: Γ.map (fun h => h.relabel j)
  exact impI (use (α ⊕ Fin 1) j Δ a
    (fun f hp => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hp,rfl⟩)) hyp)

theorem moveStamp (L : Program 3) (ctx ty head stored bs es fromStamp toStamp a : OTerm α)
    (equal : D B Γ (eqn fromStamp toStamp))
    (input : D B Γ (stampLeast L ctx ty head stored bs es fromStamp a)) :
    D B Γ (stampLeast L ctx ty head stored bs es toStamp a) := by
  have shape := exact_PackedEndpointCongruence B α Γ 5 [head,stored,fromStamp,bs,es]
    [head,stored,toStamp,bs,es]
    (.cons ⟨refl _⟩ (.cons ⟨refl _⟩ (.cons equal (.cons ⟨refl _⟩ (.cons ⟨refl _⟩ .nil)))))
  exact inputsTransport L (suc a) ![ctx,ty,labelOutput head stored fromStamp bs es]
    ![ctx,ty,labelOutput head stored toStamp bs es]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases shape (fun j => Fin.elim0 j))) i) input


#print axioms atUse
#print axioms moveStamp

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV2
