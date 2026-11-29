module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Fixed original raw-run target SHA-256 9a9dd8f004ea7dcae0c684fb91c3e61f5ba26811b595c197e45dfa405ab6120d. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind zSubst sucSubst suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1

attribute [local irreducible] programGraph

def ownClause {α : Type} (P : Program 3) (binders a cert b q w r : OTerm α) : Formula α :=
  (statLambdaWrapGraph q binders a).imp ((statWitnessWrapGraph w binders cert).imp
    ((statLambdaWrapGraph r binders b).imp (programGraph P (suc z) ![q,w,r])))

def ownMatrix {α : Type} (P : Program 3) (binders a cert b : OTerm α) : Formula (α ⊕ Fin 3) :=
  ownClause P (binders.relabel Sum.inl) (a.relabel Sum.inl) (cert.relabel Sum.inl) (b.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))

def ownRow {α : Type} (P : Program 3) (binders a cert b : OTerm α) : Formula α :=
  allBlock (ownMatrix P binders a cert b)

def ownMotive {α : Type} (P : Program 3) (a cert b : OTerm α) : Formula (α ⊕ Fin 1) :=
  ownRow P (.var (.inr 0)) (a.relabel Sum.inl) (cert.relabel Sum.inl) (b.relabel Sum.inl)

private theorem vectorSubst {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem clauseSubst {α β : Type} (P : Program 3)
    (binders a cert b q w r : OTerm α) (ts : α → OTerm β) :
    (ownClause P binders a cert b q w r).subst (fun x => emb (ts x)) =
      ownClause P (binders.subst ts) (a.subst ts) (cert.subst ts) (b.subst ts)
        (q.subst ts) (w.subst ts) (r.subst ts) := by
  simp only [ownClause,impSubst,statLambdaWrapGraph,statWitnessWrapGraph,recGraph,
    programSubst,consTermSubst,emptySubst,vectorSubst,sucSubst,zSubst]

private theorem rowSubst {α β : Type} (P : Program 3) (binders a cert b : OTerm α)
    (ts : α → OTerm β) :
    (ownRow P binders a cert b).subst (fun x => emb (ts x)) =
      ownRow P (binders.subst ts) (a.subst ts) (cert.subst ts) (b.subst ts) := by
  unfold ownRow ownMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem ownRowRename {α β : Type} (P : Program 3) (binders a cert b : OTerm α) (j : α → β) :
    (ownRow P binders a cert b).relabel j =
      ownRow P (binders.relabel j) (a.relabel j) (cert.relabel j) (b.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (ownRow P binders a cert b).subst (fun x => emb (.var (j x))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem ownMotiveCode {α : Type} (P : Program 3) (binders a cert b : OTerm α) :
    atCode (ownMotive P a cert b) binders = ownRow P binders a cert b := by
  rw [atCode,instantiate,bindEmbedding,ownMotive,rowSubst]
  simp only [liftBind,varBind]

theorem ownMotiveIndex {α : Type} (P : Program 3) (a cert b : OTerm α) (i : Fin 3) :
    atIndex (ownMotive P a cert b) i =
      ownRow P (.var (.inr i)) (a.relabel Sum.inl) (cert.relabel Sum.inl) (b.relabel Sum.inl) := by
  rw [atIndex,ownMotive,ownRowRename]
  simp only [Term.relabel_relabel,Term.relabel]
  rfl

private theorem matrixWitness {α : Type} (P : Program 3) (binders a cert b q w r : OTerm α) :
    (ownMatrix P binders a cert b).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![q,w,r] : Fin 3 → OTerm α) i))) =
        ownClause P binders a cert b q w r := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![q,w,r] : Fin 3 → OTerm α) i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var (![q,w,r] : Fin 3 → OTerm α) x)) := by
    funext x
    cases x <;> rfl
  unfold ownMatrix
  rw [he,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem ownRowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (P : Program 3) (binders a cert b q w r : OTerm α)
    (held : D B Γ (ownRow P binders a cert b)) :
    D B Γ (ownClause P binders a cert b q w r) := by
  have h := actualFiniteUniversalElimination B α 3 Γ (ownMatrix P binders a cert b)
    (fun i => emb ((![q,w,r] : Fin 3 → OTerm α) i)) held
  rw [matrixWitness] at h
  exact h

theorem ownRowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (P : Program 3) (binders a cert b : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q w r : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (ownClause P (binders.relabel j) (a.relabel j) (cert.relabel j) (b.relabel j) q w r)) :
    D B Γ (ownRow P binders a cert b) := by
  unfold ownRow
  apply actualFiniteUniversalIntroduction B α 3 Γ
  let j : α → α ⊕ Fin 3 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 3) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms ownRowUse
#print axioms ownRowIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnSyntaxProofV1
