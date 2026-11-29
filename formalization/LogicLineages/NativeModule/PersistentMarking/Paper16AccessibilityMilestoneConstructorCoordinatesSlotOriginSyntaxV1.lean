module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginSyntaxV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (allEmbeddedSubst existsEmbeddedSubst liftTermSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1

attribute [local irreducible] programGraph

variable {L : Program 3} {types : List Nat} {α β : Type}

private theorem binarySubst (p : Program 2) (u a b : OTerm α) (σ : α → OTerm β) :
    (programGraph p u ![a,b]).subst (fun x => emb (σ x)) =
      programGraph p (u.subst σ) ![a.subst σ,b.subst σ] := by
  rw [programSubst]
  have tape : (fun i => ((![a,b] : Fin 2 → OTerm α) i).subst σ) = ![a.subst σ,b.subst σ] := by
    funext i
    exact Fin.cases rfl (fun j => by obtain rfl := Fin.eq_zero j; rfl) i
  rw [tape]

private theorem fieldsSubst (c e a q : OTerm α) (σ : α → OTerm β) :
    (originFields L types c e a q).subst (fun x => emb (σ x)) =
      originFields L types (c.subst σ) (e.subst σ) (a.subst σ) (q.subst σ) := by
  simp only [originFields,conjunctionSubst,memberSubst,binarySubst]

private theorem originSubst (c e a : OTerm α) (σ : α → OTerm β) :
    (origin L types c e a).subst (fun x => emb (σ x)) =
      origin L types (c.subst σ) (e.subst σ) (a.subst σ) := by
  simp only [origin,originBody,existsEmbeddedSubst,fieldsSubst,liftTermSubst] <;> rfl

private theorem outputSubst (c e a o : OTerm α) (σ : α → OTerm β) :
    (atOutput L types c e a o).subst (fun x => emb (σ x)) =
      atOutput L types (c.subst σ) (e.subst σ) (a.subst σ) (o.subst σ) := by
  simp only [atOutput,impSubst,conjunctionSubst,memberSubst,binarySubst,originSubst]

private theorem allOutputsSubst (c e a : OTerm α) (σ : α → OTerm β) :
    (allOutputs L types c e a).subst (fun x => emb (σ x)) =
      allOutputs L types (c.subst σ) (e.subst σ) (a.subst σ) := by
  simp only [allOutputs,allOutputsBody,allEmbeddedSubst,outputSubst,liftTermSubst] <;> rfl

theorem originRename (c e a : OTerm α) (j : α → β) :
    (origin L types c e a).relabel j = origin L types (c.relabel j) (e.relabel j) (a.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (origin L types c e a).subst (fun x => emb (.var (j x))) = _
  simp only [originSubst,← termRelabelAsSubst]

theorem allOutputsRename (c e a : OTerm α) (j : α → β) :
    (allOutputs L types c e a).relabel j =
      allOutputs L types (c.relabel j) (e.relabel j) (a.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (allOutputs L types c e a).subst (fun x => emb (.var (j x))) = _
  simp only [allOutputsSubst,← termRelabelAsSubst]

theorem instantiateSeed (c e a q : OTerm α) :
    instantiate (originBody L types c e a) (emb q) = originFields L types c e a q := by
  rw [originBody,instantiate,bindEmbedding,fieldsSubst]
  simp only [liftBind,varBind]

theorem instantiateOutput (c e a o : OTerm α) :
    instantiate (allOutputsBody L types c e a) (emb o) = atOutput L types c e a o := by
  rw [allOutputsBody,instantiate,bindEmbedding,outputSubst]
  simp only [liftBind,varBind]

theorem motiveCode (c e a : OTerm α) :
    atCode (originMotive L types e a) c = allOutputs L types c e a := by
  rw [atCode,instantiate,bindEmbedding]
  change (allOutputs L types (.var (.inr 0)) (e.relabel Sum.inl) (a.relabel Sum.inl)).subst _ = _
  simp only [allOutputsSubst,liftBind,varBind]

theorem motiveIndex (e a : OTerm α) (i : Fin 3) :
    atIndex (originMotive L types e a) i =
      allOutputs L types (.var (.inr i)) (e.relabel Sum.inl) (a.relabel Sum.inl) := by
  unfold atIndex
  change (allOutputs L types (.var (.inr 0)) (e.relabel Sum.inl) (a.relabel Sum.inl)).relabel _ = _
  rw [allOutputsRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginSyntaxV1
