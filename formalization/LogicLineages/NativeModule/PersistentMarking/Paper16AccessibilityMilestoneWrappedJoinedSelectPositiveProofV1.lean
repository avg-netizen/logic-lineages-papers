module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Frozen target SHA-256 3a240fd06b03e82856947d48bbf061a37a53cf6ef854af4e3056db34f93ca339. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (allEmbeddedSubst liftTermSubst)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (notSubst)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z zRelabel zSubst emb bindEmbedding liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparseScratchMembership (scratchMember memberBase memberStep)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1 (exact_ScratchMemberConsCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp wk impI mp)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
  (exact_OpenAddressSlotsCons exact_OpenPrependSlotShape exact_AddressSlotsNilRead)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} {L : Program 3} {types : List Nat}

private theorem excludedSubst {β : Type} (c ctx out : OTerm α) (σ : α → OTerm β) :
    (zeroExcludedAt L types c ctx out).subst (fun i => emb (σ i)) =
      zeroExcludedAt L types (c.subst σ) (ctx.subst σ) (out.subst σ) := by
  have tape : (fun i => ((![c,ctx] : Fin 2 → OTerm α) i).subst σ) = ![c.subst σ,ctx.subst σ] := by
    funext i
    exact Fin.cases rfl (fun j => by obtain rfl := Fin.eq_zero j; rfl) i
  simp only [zeroExcludedAt,impSubst,programSubst,tape,notSubst,memberSubst,zSubst]

private theorem allExcludedSubst {β : Type} (c ctx : OTerm α) (σ : α → OTerm β) :
    (allZeroExcluded L types c ctx).subst (fun i => emb (σ i)) =
      allZeroExcluded L types (c.subst σ) (ctx.subst σ) := by
  simp only [allZeroExcluded,allZeroExcludedBody,allEmbeddedSubst,excludedSubst,liftTermSubst] <;> rfl

private theorem allExcludedRename {β : Type} (c ctx : OTerm α) (j : α → β) :
    (allZeroExcluded L types c ctx).relabel j = allZeroExcluded L types (c.relabel j) (ctx.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (allZeroExcluded L types c ctx).subst (fun a => emb (.var (j a))) = _
  simp only [allExcludedSubst,← termRelabelAsSubst]

private theorem atCtxCode (ctx c : OTerm α) :
    atCode (zeroExcludedMotive L types ctx) c = allZeroExcluded L types c ctx := by
  rw [atCode,instantiate,bindEmbedding]
  change (allZeroExcluded L types (.var (.inr 0)) (ctx.relabel Sum.inl)).subst _ = _
  simp only [allExcludedSubst,liftBind,varBind]

private theorem atCtxIndex (ctx : OTerm α) (i : Fin 3) :
    atIndex (zeroExcludedMotive L types ctx) i =
      allZeroExcluded L types (.var (.inr i)) (ctx.relabel Sum.inl) := by
  unfold atIndex
  change (allZeroExcluded L types (.var (.inr 0)) (ctx.relabel Sum.inl)).relabel _ = _
  rw [allExcludedRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

private theorem useExcluded (c ctx out : OTerm α)
    (all : D B Γ (allZeroExcluded L types c ctx))
    (mapped : D B Γ (programGraph (addressSlots L types) out ![c,ctx])) :
    D B Γ ((memberGraph out z).not) := by
  obtain ⟨held⟩ := all
  have opened := Derivation.universalElimination (emb out) held
  rw [allZeroExcludedBody,instantiate,bindEmbedding,excludedSubst] at opened
  apply mp (show D B Γ (zeroExcludedAt L types c ctx out) from ?_) mapped
  exact ⟨by simpa only [liftBind,varBind] using opened⟩

private theorem emptyMap (ctx out : OTerm α)
    (mapped : D B Γ (programGraph (addressSlots L types) out ![z,ctx])) :
    D B Γ ((memberGraph out z).not) := by
  have eq := exact_AddressSlotsNilRead L types B α Γ ctx out mapped
  apply impI
  have first : D B ((memberGraph out z) :: Γ) (memberGraph z z) :=
    headTransport scratchMember (suc z) out z ![z] (wk eq) hyp
  have impossible := nilRecover memberBase memberStep (suc z) ![z] first
  exact (valueUnique memberBase (suc z) z ![z] impossible (constantZeroValue ![z])).map sucNeZeroApply

private theorem consMap (c h t ctx out : OTerm α)
    (cell : D B Γ (consGraph c h t)) (tail : D B Γ (allZeroExcluded L types t ctx))
    (mapped : D B Γ (programGraph (addressSlots L types) out ![c,ctx])) :
    D B Γ ((memberGraph out z).not) := by
  let goal := (memberGraph out z).not
  apply exact_OpenAddressSlotsCons L types B α Γ c h t ctx out goal cell mapped
  intro β j Δ prev keep rest written
  let o := out.relabel j
  let a := h.relabel j
  let old := t.relabel j
  let cp := ctx.relabel j
  have law := renameInto tail j Δ keep
  rw [allExcludedRename] at law
  have no := useExcluded old cp prev law rest
  change D B Δ ((memberGraph out z).relabel j).not
  rw [graphRename,zRelabel]
  apply exact_OpenPrependSlotShape L types B β Δ a prev cp o ((memberGraph o z).not) written
  · intro γ k Ξ stay _ same
    have absent := renameInto no k Ξ stay
    change D B Ξ ((memberGraph prev z).relabel k).not at absent
    rw [graphRename,zRelabel] at absent
    change D B Ξ ((memberGraph o z).relabel k).not
    rw [graphRename,zRelabel]
    apply impI
    exact mp (wk absent) (headTransport scratchMember (suc z) (o.relabel k) (prev.relabel k)
      ![z] (wk same) hyp)
  · intro γ k Ξ pred stay _ added
    have absent := renameInto no k Ξ stay
    change D B Ξ ((memberGraph prev z).relabel k).not at absent
    rw [graphRename,zRelabel] at absent
    change D B Ξ ((memberGraph o z).relabel k).not
    rw [graphRename,zRelabel]
    apply impI
    apply stationaryCases (exact_ScratchMemberConsCases B γ _ (o.relabel k) (suc pred) (prev.relabel k)
      z (wk added) hyp)
    · exact hyp.map sucNeZeroApply
    · exact mp (wk (wk absent)) hyp

private theorem mapConstructors (ctx : OTerm α) :
    D B Γ (constructors (zeroExcludedMotive L types ctx)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (zeroExcludedMotive L types ctx))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let c : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let cp := ctx.relabel j
  let C := consGraph c h t
  let T := allZeroExcluded L types t cp
  let Δ := T :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (zeroExcludedMotive L types ctx) 2).imp (atIndex (zeroExcludedMotive L types ctx) 0)))
  simp only [atCtxIndex]
  apply impI
  apply impI
  let k : (α ⊕ Fin 3) → (α ⊕ Fin 3) ⊕ Fin 1 := Sum.inl
  let Ξ := Δ.map weaken
  have keep (f : Formula (α ⊕ Fin 3)) (held : f ∈ Δ) : f.relabel k ∈ Ξ :=
    List.mem_map.mpr ⟨f,held,rfl⟩
  have cell : D B Δ C := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have law : D B Δ T := hyp
  have cell' := renameInto cell k Ξ keep
  have law' := renameInto law k Ξ keep
  simp only [C,consGraphRename] at cell'
  simp only [T,allExcludedRename] at law'
  let out : OTerm ((α ⊕ Fin 3) ⊕ Fin 1) := .var (.inr 0)
  let G := programGraph (addressSlots L types) out ![c.relabel k,cp.relabel k]
  have step : D B (G :: Ξ) ((memberGraph out z).not) :=
    consMap (c.relabel k) (h.relabel k) (t.relabel k) (cp.relabel k) out (wk cell') (wk law') hyp
  exact ⟨Derivation.universalIntroduction (Classical.choice (impI step))⟩

theorem exact_OpenAddressSlotsExcludesZero : OpenAddressSlotsExcludesZero := by
  intro L types B α Γ c ctx out held
  let j : α → α ⊕ Fin 1 := Sum.inl
  let cp := ctx.relabel j
  let u : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let G := programGraph (addressSlots L types) u ![z,cp]
  have nil : D B (G :: Γ.map weaken) ((memberGraph u z).not) := emptyMap cp u hyp
  have base : D B Γ (atCode (zeroExcludedMotive L types ctx) z) := by
    rw [atCtxCode]
    change D B Γ (allZeroExcluded L types z ctx)
    have initial : D B (Γ.map weaken) (allZeroExcludedBody L types z ctx) := by
      rw [allZeroExcludedBody,zRelabel]
      exact impI nil
    exact ⟨Derivation.universalIntroduction (Classical.choice initial)⟩
  have laws : D B Γ (premises (zeroExcludedMotive L types ctx)) := andI base (mapConstructors ctx)
  have all := actualOriginalListInductionAtCode B α Γ (zeroExcludedMotive L types ctx) c laws
  rw [atCtxCode] at all
  exact useExcluded c ctx out all held

#print axioms exact_OpenAddressSlotsExcludesZero

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveProofV1
