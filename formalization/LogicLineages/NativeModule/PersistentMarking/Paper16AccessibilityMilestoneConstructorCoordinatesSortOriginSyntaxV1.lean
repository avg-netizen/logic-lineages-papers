module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginSyntaxV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (allEmbeddedSubst liftTermSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind z zRelabel eqnSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp)

attribute [local irreducible] programGraph

variable {p : Program 2} {ins : Bool} {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem pairSubst (p : Program 2) (out c e : OTerm α) (σ : α → OTerm β) :
    (programGraph p out ![c,e]).subst (fun a => emb (σ a)) =
      programGraph p (out.subst σ) ![c.subst σ,e.subst σ] := by
  rw [programSubst]
  have tape : (fun i => ((![c,e] : Fin 2 → OTerm α) i).subst σ) = ![c.subst σ,e.subst σ] := by
    funext i
    exact Fin.cases rfl (fun j => by obtain rfl := Fin.eq_zero j; rfl) i
  rw [tape]

private theorem memberOriginSubst (c e a : OTerm α) (σ : α → OTerm β) :
    (memberOrigin ins c e a).subst (fun k => emb (σ k)) =
      memberOrigin ins (c.subst σ) (e.subst σ) (a.subst σ) := by
  cases ins
  · exact memberSubst c a σ
  · change ((ID1Completion.InternalTagArithmeticSyntaxProof.eqn e a).subst _ ⊔
      (NumberedWindowInternalSparseScratchMembershipTargets.memberGraph c a).subst _) = _
    simp only [eqnSubst,memberSubst,memberOrigin,ite_true]

private theorem outputOriginSubst (c e a out : OTerm α) (σ : α → OTerm β) :
    (outputOrigin p ins c e a out).subst (fun k => emb (σ k)) =
      outputOrigin p ins (c.subst σ) (e.subst σ) (a.subst σ) (out.subst σ) := by
  simp only [outputOrigin,impSubst,conjunctionSubst,memberSubst,pairSubst,memberOriginSubst]

private theorem allOriginSubst (c e a : OTerm α) (σ : α → OTerm β) :
    (allOutputOrigins p ins c e a).subst (fun k => emb (σ k)) =
      allOutputOrigins p ins (c.subst σ) (e.subst σ) (a.subst σ) := by
  simp only [allOutputOrigins,allOutputOriginsBody,allEmbeddedSubst,outputOriginSubst,liftTermSubst] <;> rfl

theorem memberOriginRename (c e a : OTerm α) (j : α → β) :
    (memberOrigin ins c e a).relabel j = memberOrigin ins (c.relabel j) (e.relabel j) (a.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (memberOrigin ins c e a).subst (fun k => emb (.var (j k))) = _
  simp only [memberOriginSubst,← termRelabelAsSubst]

theorem allOriginRename (c e a : OTerm α) (j : α → β) :
    (allOutputOrigins p ins c e a).relabel j =
      allOutputOrigins p ins (c.relabel j) (e.relabel j) (a.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (allOutputOrigins p ins c e a).subst (fun k => emb (.var (j k))) = _
  simp only [allOriginSubst,← termRelabelAsSubst]

private theorem originAtCode (c e a : OTerm α) :
    atCode (outputOriginMotive p ins e a) c = allOutputOrigins p ins c e a := by
  rw [atCode,instantiate,bindEmbedding]
  change (allOutputOrigins p ins (.var (.inr 0)) (e.relabel Sum.inl) (a.relabel Sum.inl)).subst _ = _
  simp only [allOriginSubst,liftBind,varBind]

private theorem originAtIndex (e a : OTerm α) (i : Fin 3) :
    atIndex (outputOriginMotive p ins e a) i =
      allOutputOrigins p ins (.var (.inr i)) (e.relabel Sum.inl) (a.relabel Sum.inl) := by
  unfold atIndex
  change (allOutputOrigins p ins (.var (.inr 0)) (e.relabel Sum.inl) (a.relabel Sum.inl)).relabel _ = _
  rw [allOriginRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

theorem useMemberOrigin (c e a out : OTerm α)
    (h : Nonempty (Derivation B Γ (allOutputOrigins p ins c e a))) :
    Nonempty (Derivation B Γ (outputOrigin p ins c e a out)) := by
  obtain ⟨h⟩ := h
  have d := Derivation.universalElimination (emb out) h
  rw [allOutputOriginsBody,instantiate,bindEmbedding,outputOriginSubst] at d
  simpa only [liftBind,varBind] using (show Nonempty (Derivation B Γ _) from ⟨d⟩)

private theorem onAllCons (law : ListOriginCons p ins) (c h t e a : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph c h t)))
    (ih : Nonempty (Derivation B Γ (allOutputOrigins p ins t e a))) :
    Nonempty (Derivation B Γ (allOutputOrigins p ins c e a)) := by
  let j : α → α ⊕ Fin 1 := Sum.inl
  let Δ := Γ.map weaken
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ := List.mem_map.mpr ⟨f,hf,rfl⟩
  have cell' := renameInto cell j Δ keep
  rw [consGraphRename] at cell'
  have ih' := renameInto ih j Δ keep
  rw [allOriginRename] at ih'
  obtain ⟨done⟩ := law B _ Δ (c.relabel j) (h.relabel j) (t.relabel j)
    (e.relabel j) (a.relabel j) (.var (.inr 0)) cell' ih'
  exact ⟨Derivation.universalIntroduction done⟩

private theorem constructorLaw (law : ListOriginCons p ins) (e a : OTerm α) :
    Nonempty (Derivation B Γ (constructors (outputOriginMotive p ins e a))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (outputOriginMotive p ins e a))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let c : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph c h t
  let H := allOutputOrigins p ins t (e.relabel j) (a.relabel j)
  let Δ := H :: C :: Γ.map (fun f => f.relabel j)
  change Nonempty (Derivation B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (outputOriginMotive p ins e a) 2).imp
      (atIndex (outputOriginMotive p ins e a) 0))))
  simp only [originAtIndex]
  have cell : Nonempty (Derivation B Δ C) :=
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have ih : Nonempty (Derivation B Δ H) := hyp
  obtain ⟨done⟩ := onAllCons law c h t (e.relabel j) (a.relabel j) cell ih
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_MemberOriginListInduction (empty : ListOriginNil p ins) (cons : ListOriginCons p ins) :
    ListMemberOrigin p ins := by
  intro B α Γ c e a out
  have emptyBody : Nonempty (Derivation B (Γ.map weaken) (allOutputOriginsBody p ins z e a)) := by
    rw [allOutputOriginsBody,zRelabel]
    exact empty B _ _ (e.relabel Sum.inl) (a.relabel Sum.inl) (.var (.inr 0))
  obtain ⟨d⟩ := emptyBody
  have initial : Nonempty (Derivation B Γ (atCode (outputOriginMotive p ins e a) z)) := by
    rw [originAtCode]
    exact ⟨Derivation.universalIntroduction d⟩
  have induction : Nonempty (Derivation B Γ (premises (outputOriginMotive p ins e a))) :=
    andI initial (constructorLaw cons e a)
  have done := actualOriginalListInductionAtCode B α Γ (outputOriginMotive p ins e a) c induction
  rw [originAtCode] at done
  exact useMemberOrigin c e a out done

#print axioms exact_MemberOriginListInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginSyntaxV1
