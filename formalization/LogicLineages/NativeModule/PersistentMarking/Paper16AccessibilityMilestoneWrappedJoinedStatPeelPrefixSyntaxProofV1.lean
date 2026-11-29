module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

/-! Frozen target SHA-256 2799bba6073e102cb910a41c30c12aa6363fb2df252cb98d725b8ae229f20514. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind nextEmbedding nextTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixTargetsV1

attribute [local irreducible] programGraph

private theorem vectorSubst1 {α β : Type} (a : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![a] : Fin 1 → OTerm α) i).subst ts) = ![a.subst ts] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem vectorSubst2 {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem dataSubst {α β : Type} (q r a b binders : OTerm α) (ts : α → OTerm β) :
    (peelPrefixData q r a b binders).subst (fun x => emb (ts x)) =
      peelPrefixData (q.subst ts) (r.subst ts) (a.subst ts) (b.subst ts) (binders.subst ts) := by
  simp only [peelPrefixData,conjunctionSubst,statLambdaWrapGraph,recGraph,
    programSubst,consTermSubst,emptySubst]

private theorem prefixSubst {α β : Type} (q r a b : OTerm α) (ts : α → OTerm β) :
    (hasPeelPrefix q r a b).subst (fun x => emb (ts x)) =
      hasPeelPrefix (q.subst ts) (r.subst ts) (a.subst ts) (b.subst ts) := by
  unfold hasPeelPrefix peelPrefixBody
  rw [existsSubst,liftedEmbedding]
  simp only [dataSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem peelPrefixRename {α β : Type} (q r a b : OTerm α) (j : α → β) :
    (hasPeelPrefix q r a b).relabel j =
      hasPeelPrefix (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (hasPeelPrefix q r a b).subst (fun x => emb (.var (j x))) = _
  rw [prefixSubst]
  simp only [← termRelabelAsSubst]

private theorem clauseSubst {α β : Type} (fuel q r start stop a b : OTerm α) (ts : α → OTerm β) :
    (peelPrefixClause fuel q r start stop a b).subst (fun x => emb (ts x)) =
      peelPrefixClause (fuel.subst ts) (q.subst ts) (r.subst ts)
        (start.subst ts) (stop.subst ts) (a.subst ts) (b.subst ts) := by
  simp only [peelPrefixClause,impSubst,consGraph,programSubst,consTermSubst,emptySubst,
    vectorSubst1,vectorSubst2,unary,prefixSubst]

private theorem rowSubst {α β : Type} (fuel : OTerm α) (ts : α → OTerm β) :
    (peelPrefixRow fuel).subst (fun x => emb (ts x)) = peelPrefixRow (fuel.subst ts) := by
  unfold peelPrefixRow peelPrefixMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem peelPrefixRowRename {α β : Type} (fuel : OTerm α) (j : α → β) :
    (peelPrefixRow fuel).relabel j = peelPrefixRow (fuel.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (peelPrefixRow fuel).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem peelPrefixRowInstantiate {α : Type} (fuel : OTerm (α ⊕ Fin 1)) (n : OTerm α) :
    instantiate (peelPrefixRow fuel) (emb n) = peelPrefixRow (fuel.subst (ID1Completion.InternalTagArithmeticSyntaxProof.bindTerm n)) := by
  rw [instantiate,bindEmbedding,rowSubst]

theorem peelPrefixRowSuccessor {α : Type} (fuel : OTerm (α ⊕ Fin 1)) :
    successorInstance (peelPrefixRow fuel) = peelPrefixRow (fuel.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,rowSubst]

private theorem matrixWitness {α : Type} (fuel q r start stop a b : OTerm α) :
    (peelPrefixMatrix fuel).subst (Sum.elim FirstOrder.Language.Term.var
      (fun i => emb ((![q,r,start,stop,a,b] : Fin 6 → OTerm α) i))) =
      peelPrefixClause fuel q r start stop a b := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![q,r,start,stop,a,b] : Fin 6 → OTerm α) i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var (![q,r,start,stop,a,b] : Fin 6 → OTerm α) x)) := by
    funext x
    cases x <;> rfl
  unfold peelPrefixMatrix
  rw [he,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem rowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (fuel q r start stop a b : OTerm α) (held : D B Γ (peelPrefixRow fuel)) :
    D B Γ (peelPrefixClause fuel q r start stop a b) := by
  have h := actualFiniteUniversalElimination B α 6 Γ (peelPrefixMatrix fuel)
    (fun i => emb ((![q,r,start,stop,a,b] : Fin 6 → OTerm α) i)) held
  rw [matrixWitness] at h
  exact h

theorem rowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (fuel : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q r start stop a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (peelPrefixClause (fuel.relabel j) q r start stop a b)) :
    D B Γ (peelPrefixRow fuel) := by
  unfold peelPrefixRow
  apply actualFiniteUniversalIntroduction B α 6 Γ
  let j : α → α ⊕ Fin 6 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 6) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
    (.var (.inr 3)) (.var (.inr 4)) (.var (.inr 5))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

theorem providePrefix {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (q r a b binders : OTerm α) (held : D B Γ (peelPrefixData q r a b binders)) :
    D B Γ (hasPeelPrefix q r a b) := by
  obtain ⟨h⟩ := held
  apply Nonempty.intro
  apply Derivation.existentialIntroduction (emb binders)
  change Derivation B Γ (instantiate (peelPrefixBody q r a b) (emb binders))
  rw [instantiate,bindEmbedding,peelPrefixBody,dataSubst]
  simp only [liftBind,varBind]
  exact h

theorem prefixCases {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (q r a b : OTerm α) (goal : Formula α) (held : D B Γ (hasPeelPrefix q r a b))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (binders : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (peelPrefixData (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) binders) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  obtain ⟨h⟩ := held
  let j : α → α ⊕ Fin 1 := Sum.inl
  let row := peelPrefixBody q r a b
  let Δ := row :: Γ.map (fun f => f.relabel j)
  obtain ⟨used⟩ := next (α ⊕ Fin 1) j Δ (.var (.inr 0))
    (fun f mem => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.existentialElimination h used⟩

#print axioms rowUse
#print axioms rowIntro
#print axioms providePrefix
#print axioms prefixCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixSyntaxProofV1
