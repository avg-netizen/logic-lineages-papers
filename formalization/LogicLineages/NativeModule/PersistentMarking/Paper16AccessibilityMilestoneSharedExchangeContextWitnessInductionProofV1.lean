module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof

/-! Frozen target 3fbe9a3aba0bebc23777e217a73a78b5cd075917327b6cfdad3f3f881d307b3e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind eqnSubst sucSubst zSubst)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowSubst)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem tape2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

private theorem tape3Subst {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i

private theorem tape5Subst {α β : Type} (a b c d e : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 5 => ((![a,b,c,d,e] : Fin 5 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts,d.subst ts,e.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))))) i

private theorem resultSubst {α β : Type} (raw : Program 5)
    (ctx ty q r bound fresh : OTerm α) (ts : α → OTerm β) :
    (boundedContextResult raw ctx ty q r bound fresh).subst (fun a => emb (ts a)) =
      boundedContextResult raw (ctx.subst ts) (ty.subst ts) (q.subst ts)
        (r.subst ts) (bound.subst ts) (fresh.subst ts) := by
  simp only [boundedContextResult,conjunctionSubst,programSubst,tape5Subst,orderSubst,sucSubst,zSubst]

private theorem outputSubst {α β : Type} (raw : Program 5)
    (ctx ty q r bound : OTerm α) (ts : α → OTerm β) :
    (boundedContextOutput raw ctx ty q r bound).subst (fun a => emb (ts a)) =
      boundedContextOutput raw (ctx.subst ts) (ty.subst ts) (q.subst ts) (r.subst ts) (bound.subst ts) := by
  unfold boundedContextOutput boundedContextOutputBody
  rw [existsSubst,liftedEmbedding]
  simp only [resultSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem boundedContextOutputRename {α β : Type} (raw : Program 5)
    (ctx ty q r bound : OTerm α) (j : α → β) :
    (boundedContextOutput raw ctx ty q r bound).relabel j =
      boundedContextOutput raw (ctx.relabel j) (ty.relabel j) (q.relabel j)
        (r.relabel j) (bound.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundedContextOutput raw ctx ty q r bound).subst (fun a => emb (.var (j a))) = _
  rw [outputSubst]
  simp only [← termRelabelAsSubst]

private theorem factsSubst {α β : Type} (Q : Program 3) (raw : Program 5)
    (w : OTerm α) (v : Fin 7 → OTerm α) (ts : α → OTerm β) :
    (boundedContextFacts Q raw w v).subst (fun a => emb (ts a)) =
      boundedContextFacts Q raw (w.subst ts) (fun i => (v i).subst ts) := by
  simp only [boundedContextFacts,conjunctionSubst,programSubst,tape2Subst,tape5Subst,
    windowSubst,orderSubst,sucSubst,zSubst]

theorem boundedContextFactsRename {α β : Type} (Q : Program 3) (raw : Program 5) (w : OTerm α)
    (v : Fin 7 → OTerm α) (j : α → β) :
    (boundedContextFacts Q raw w v).relabel j =
      boundedContextFacts Q raw (w.relabel j) (fun i => (v i).relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundedContextFacts Q raw w v).subst (fun a => emb (.var (j a))) = _
  rw [factsSubst]
  simp only [← termRelabelAsSubst]

private theorem lawSubst {α β : Type} (Q : Program 3)
    (raw : Program 5) (w : OTerm α) (v : Fin 7 → OTerm α) (ts : α → OTerm β) :
    (boundedContextLaw Q raw w v).subst (fun a => emb (ts a)) =
      boundedContextLaw Q raw (w.subst ts) (fun i => (v i).subst ts) := by
  simp only [boundedContextLaw,impSubst,factsSubst,outputSubst]

private theorem atSubst {α β : Type} (Q : Program 3)
    (raw : Program 5) (w : OTerm α) (ts : α → OTerm β) :
    (boundedContextAt Q raw w).subst (fun a => emb (ts a)) =
      boundedContextAt Q raw (w.subst ts) := by
  unfold boundedContextAt boundedContextMatrix
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

private theorem atRename {α β : Type} (Q : Program 3)
    (raw : Program 5) (w : OTerm α) (j : α → β) :
    (boundedContextAt Q raw w).relabel j = boundedContextAt Q raw (w.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundedContextAt Q raw w).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem boundedContextBelowRename {α β : Type} (Q : Program 3)
    (raw : Program 5) (w : OTerm α) (j : α → β) :
    (boundedContextBelow Q raw w).relabel j = boundedContextBelow Q raw (w.relabel j) := by
  unfold boundedContextBelow
  rw [belowRename]
  unfold boundedContextPredicate
  rw [atRename]
  rfl

private theorem instantiateAt (Q : Program 3)
    (raw : Program 5) (w : OTerm α) :
    instantiate (boundedContextPredicate Q raw) (emb w) = boundedContextAt Q raw w := by
  rw [boundedContextPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (Q : Program 3)
    (raw : Program 5) :
    lift (boundedContextPredicate Q raw (α := α)) =
      boundedContextPredicate Q raw (α := α ⊕ Fin 1) := by
  unfold lift boundedContextPredicate
  rw [atRename]
  rfl

private theorem lawWitness (Q : Program 3)
    (raw : Program 5) (w : OTerm α) (v : Fin 7 → OTerm α) :
    (boundedContextMatrix Q raw w).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      boundedContextLaw Q raw w v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [boundedContextMatrix,lawSubst,witnessLift,Term.subst,Sum.elim_inr]

theorem boundedContextOutputIntro (raw : Program 5)
    (ctx ty q r bound fresh : OTerm α)
    (held : D B Γ (boundedContextResult raw ctx ty q r bound fresh)) :
    D B Γ (boundedContextOutput raw ctx ty q r bound) := by
  obtain ⟨h⟩ := held
  apply Nonempty.intro
  apply Derivation.existentialIntroduction (emb fresh)
  change Derivation B Γ (instantiate (boundedContextOutputBody raw ctx ty q r bound) (emb fresh))
  rw [instantiate,bindEmbedding,boundedContextOutputBody,resultSubst]
  simp only [liftBind,varBind]
  exact h

theorem boundedContextOutputOpen (raw : Program 5)
    (ctx ty q r bound : OTerm α) (goal : Formula α)
    (held : D B Γ (boundedContextOutput raw ctx ty q r bound))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fresh : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (boundedContextResult raw (ctx.relabel j) (ty.relabel j)
        (q.relabel j) (r.relabel j) (bound.relabel j) fresh) → D B Δ (goal.relabel j)) : D B Γ goal := by
  obtain ⟨h⟩ := held
  let j : α → α ⊕ Fin 1 := Sum.inl
  let row := boundedContextOutputBody raw ctx ty q r bound
  let Δ := row :: Γ.map (fun f => f.relabel j)
  obtain ⟨used⟩ := use (α ⊕ Fin 1) j Δ (.var (.inr 0))
    (fun p mem => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,mem,rfl⟩))
    ⟨.hypothesis List.mem_cons_self⟩
  exact ⟨.existentialElimination h used⟩

private theorem atUse (Q : Program 3)
    (raw : Program 5) (w : OTerm α) (v : Fin 7 → OTerm α)
    (held : D B Γ (boundedContextAt Q raw w))
    (facts : D B Γ (boundedContextFacts Q raw w v)) :
    D B Γ (boundedContextOutput raw (v 0) (v 1) (v 2) (v 3) (v 6)) := by
  obtain ⟨law⟩ := elimination B α 7 Γ (boundedContextMatrix Q raw w) (fun i => emb (v i)) held
  rw [lawWitness] at law
  obtain ⟨f⟩ := facts
  exact ⟨Derivation.implicationElimination law f⟩

theorem exact_PreviousBoundedContextWitness (Q : Program 3)
    (raw : Program 5) (w child : OTerm α) (v : Fin 7 → OTerm α)
    (lower : D B Γ (ltF child w)) (earlier : D B Γ (boundedContextBelow Q raw w))
    (facts : D B Γ (boundedContextFacts Q raw child v)) :
    D B Γ (boundedContextOutput raw (v 0) (v 1) (v 2) (v 3) (v 6)) := by
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have childLaw := Derivation.universalElimination (emb child) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (w.relabel Sum.inl)).imp (boundedContextPredicate Q raw))
      (emb child)) at childLaw
  rw [belowElimSyntax,instantiateAt] at childLaw
  exact atUse Q raw child v ⟨Derivation.implicationElimination childLaw less⟩ facts

private theorem blockStep (Q : Program 3)
    (raw : Program 5) (w : OTerm α)
    (step : BoundedContextStepAt Q raw B)
    (earlier : D B Γ (boundedContextBelow Q raw w)) :
    D B Γ (boundedContextAt Q raw w) := by
  let j : α → α ⊕ Fin 7 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 7 → OTerm (α ⊕ Fin 7) := fun i => .var (.inr i)
  apply introduction B α 7 Γ (boundedContextMatrix Q raw w)
  let premise := boundedContextFacts Q raw (w.relabel j) v
  have keep : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  have prev : D B (premise :: Δ) (boundedContextBelow Q raw (w.relabel j)) := by
    simpa only [boundedContextBelowRename] using renameInto earlier j (premise :: Δ) keep
  obtain ⟨done⟩ := step (α ⊕ Fin 7) (premise :: Δ) (w.relabel j) v prev
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction done⟩

theorem exact_BoundedContextWitnessFromStep (Q : Program 3)
    (raw : Program 5) (step : BoundedContextStepAt Q raw B)
    (w : OTerm α) (v : Fin 7 → OTerm α)
    (facts : D B Γ (boundedContextFacts Q raw w v)) :
    D B Γ (boundedContextOutput raw (v 0) (v 1) (v 2) (v 3) (v 6)) := by
  let motive := boundedContextPredicate Q raw (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (boundedContextPredicate Q raw (α := α))) key :: Γ.map weaken)
      (boundedContextAt Q raw key)
    rw [predicateLift]
    exact blockStep Q raw key step ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb w) all
  change Derivation B Γ (instantiate (boundedContextPredicate Q raw) (emb w)) at here
  rw [instantiateAt] at here
  exact atUse Q raw w v ⟨here⟩ facts

#print axioms boundedContextOutputIntro
#print axioms boundedContextOutputOpen
#print axioms boundedContextBelowRename
#print axioms boundedContextFactsRename
#print axioms boundedContextOutputRename
#print axioms exact_PreviousBoundedContextWitness
#print axioms exact_BoundedContextWitnessFromStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
