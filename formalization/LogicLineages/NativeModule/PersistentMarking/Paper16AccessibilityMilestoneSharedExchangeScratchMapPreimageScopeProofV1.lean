module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind sucSubst zSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1

attribute [local irreducible] programGraph

private theorem graphSubst2 {α β : Type} (P : Program 2) (o a b : OTerm α) (ts : α → OTerm β) :
    (programGraph P o ![a,b]).subst (fun x => emb (ts x)) = programGraph P (o.subst ts) ![a.subst ts,b.subst ts] := by
  rw [programSubst]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

private theorem graphSubst3 {α β : Type} (P : Program 3) (o a b c : OTerm α) (ts : α → OTerm β) :
    (programGraph P o ![a,b,c]).subst (fun x => emb (ts x)) =
      programGraph P (o.subst ts) ![a.subst ts,b.subst ts,c.subst ts] := by
  rw [programSubst]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i

private theorem memberSubst {α β : Type} (source key : OTerm α) (ts : α → OTerm β) :
    (memberGraph source key).subst (fun x => emb (ts x)) = memberGraph (source.subst ts) (key.subst ts) := by
  simp only [memberGraph,graphSubst2,sucSubst,zSubst]

private theorem dataSubst {α β : Type} (F : Program 3)
    (arg depth source image picked : OTerm α) (ts : α → OTerm β) :
    (scratchMapPreimageData F arg depth source image picked).subst (fun x => emb (ts x)) =
      scratchMapPreimageData F (arg.subst ts) (depth.subst ts) (source.subst ts) (image.subst ts) (picked.subst ts) := by
  simp only [scratchMapPreimageData,conjunctionSubst,memberSubst,graphSubst3]

private theorem hasSubst {α β : Type} (F : Program 3) (arg depth source image : OTerm α) (ts : α → OTerm β) :
    (scratchMapHasPreimage F arg depth source image).subst (fun x => emb (ts x)) =
      scratchMapHasPreimage F (arg.subst ts) (depth.subst ts) (source.subst ts) (image.subst ts) := by
  unfold scratchMapHasPreimage scratchMapPreimageBody
  rw [existsSubst,liftedEmbedding]
  simp only [dataSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem scratchMapHasPreimageRename {α β : Type} (F : Program 3)
    (arg depth source image : OTerm α) (j : α → β) :
    (scratchMapHasPreimage F arg depth source image).relabel j =
      scratchMapHasPreimage F (arg.relabel j) (depth.relabel j) (source.relabel j) (image.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (scratchMapHasPreimage F arg depth source image).subst (fun a => emb (.var (j a))) = _
  rw [hasSubst]
  simp only [← termRelabelAsSubst]

private theorem clauseSubst {α β : Type} (F : Program 3)
    (arg depth source mapped image : OTerm α) (ts : α → OTerm β) :
    (scratchMapPreimageClause F arg depth source mapped image).subst (fun x => emb (ts x)) =
      scratchMapPreimageClause F (arg.subst ts) (depth.subst ts) (source.subst ts) (mapped.subst ts) (image.subst ts) := by
  simp only [scratchMapPreimageClause,scratchMapPreimageFacts,impSubst,conjunctionSubst,graphSubst3,
    memberSubst,hasSubst]

private theorem rowSubst {α β : Type} (F : Program 3) (arg depth source : OTerm α) (ts : α → OTerm β) :
    (scratchMapPreimageRow F arg depth source).subst (fun x => emb (ts x)) =
      scratchMapPreimageRow F (arg.subst ts) (depth.subst ts) (source.subst ts) := by
  unfold scratchMapPreimageRow scratchMapPreimageMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem scratchMapPreimageRowRename {α β : Type} (F : Program 3) (arg depth source : OTerm α) (j : α → β) :
    (scratchMapPreimageRow F arg depth source).relabel j =
      scratchMapPreimageRow F (arg.relabel j) (depth.relabel j) (source.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (scratchMapPreimageRow F arg depth source).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

def scratchMapPreimageInvariant {α : Type} (F : Program 3) (arg depth : OTerm α) : Formula (α ⊕ Fin 1) :=
  scratchMapPreimageRow F (arg.relabel Sum.inl) (depth.relabel Sum.inl) (.var (.inr 0))

theorem scratchMapPreimageAtCode {α : Type} (F : Program 3) (arg depth source : OTerm α) :
    atCode (scratchMapPreimageInvariant F arg depth) source = scratchMapPreimageRow F arg depth source := by
  rw [atCode,instantiate,bindEmbedding,scratchMapPreimageInvariant,rowSubst]
  simp only [liftBind,varBind]

theorem scratchMapPreimageAtIndex {α : Type} (F : Program 3) (arg depth : OTerm α) (i : Fin 3) :
    atIndex (scratchMapPreimageInvariant F arg depth) i =
      scratchMapPreimageRow F (arg.relabel Sum.inl) (depth.relabel Sum.inl) (.var (.inr i)) := by
  unfold atIndex scratchMapPreimageInvariant
  rw [scratchMapPreimageRowRename]
  simp only [Term.relabel_relabel]
  rfl

private theorem matrixWitness {α : Type} (F : Program 3) (arg depth source mapped image : OTerm α) :
    (scratchMapPreimageMatrix F arg depth source).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![mapped,image] : Fin 2 → OTerm α) i))) =
      scratchMapPreimageClause F arg depth source mapped image := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![mapped,image] : Fin 2 → OTerm α) i)) =
      fun x => emb (Sum.elim FirstOrder.Language.Term.var (![mapped,image] : Fin 2 → OTerm α) x) := by
    funext x
    cases x <;> rfl
  rw [he,scratchMapPreimageMatrix,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem scratchMapPreimageRowUse (F : Program 3) (arg depth source mapped image : OTerm α)
    (held : D B Γ (scratchMapPreimageRow F arg depth source))
    (reports : D B Γ (scratchMapPreimageFacts F arg depth source mapped image)) :
    D B Γ (scratchMapHasPreimage F arg depth source image) := by
  have found := actualFiniteUniversalElimination B α 2 Γ (scratchMapPreimageMatrix F arg depth source)
    (fun i => emb ((![mapped,image] : Fin 2 → OTerm α) i)) held
  rw [matrixWitness] at found
  obtain ⟨rule⟩ := found
  obtain ⟨row⟩ := reports
  exact ⟨.implicationElimination rule row⟩

theorem scratchMapPreimageRowIntro (F : Program 3) (arg depth source : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mapped image : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (scratchMapPreimageClause F (arg.relabel j) (depth.relabel j) (source.relabel j) mapped image)) :
    D B Γ (scratchMapPreimageRow F arg depth source) := by
  unfold scratchMapPreimageRow
  apply actualFiniteUniversalIntroduction B α 2 Γ
  let j : α → α ⊕ Fin 2 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

theorem provideScratchMapPreimage (F : Program 3) (arg depth source image picked : OTerm α)
    (held : D B Γ (scratchMapPreimageData F arg depth source image picked)) :
    D B Γ (scratchMapHasPreimage F arg depth source image) := by
  obtain ⟨h⟩ := held
  apply Nonempty.intro
  apply Derivation.existentialIntroduction (emb picked)
  change Derivation B Γ (instantiate (scratchMapPreimageBody F arg depth source image) (emb picked))
  rw [instantiate,bindEmbedding,scratchMapPreimageBody,dataSubst]
  simp only [liftBind,varBind]
  exact h

theorem openScratchMapPreimage (F : Program 3) (arg depth source image : OTerm α) (goal : Formula α)
    (held : D B Γ (scratchMapHasPreimage F arg depth source image))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (picked : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (scratchMapPreimageData F (arg.relabel j) (depth.relabel j) (source.relabel j) (image.relabel j) picked) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  obtain ⟨h⟩ := held
  let j : α → α ⊕ Fin 1 := Sum.inl
  let row := scratchMapPreimageBody F arg depth source image
  let Δ := row :: Γ.map (fun f => f.relabel j)
  obtain ⟨used⟩ := use (α ⊕ Fin 1) j Δ (.var (.inr 0))
    (fun f mem => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
    ⟨.hypothesis List.mem_cons_self⟩
  exact ⟨.existentialElimination h used⟩

#print axioms scratchMapHasPreimageRename
#print axioms scratchMapPreimageRowRename
#print axioms scratchMapPreimageAtCode
#print axioms scratchMapPreimageAtIndex
#print axioms scratchMapPreimageRowUse
#print axioms scratchMapPreimageRowIntro
#print axioms provideScratchMapPreimage
#print axioms openScratchMapPreimage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageScopeProofV1
