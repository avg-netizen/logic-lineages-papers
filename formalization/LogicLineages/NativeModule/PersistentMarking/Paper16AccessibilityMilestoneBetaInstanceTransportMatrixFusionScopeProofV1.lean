module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst zSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (boundTermSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

attribute [local irreducible] programGraph

theorem matrixFusionInputsSubst {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) =
      ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem columnSubst {α β : Type} (term : Bool) (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α) (ts : α → OTerm β) :
    (fusionColumn term F G J raw env arg pushed depth intermediate result).subst
      (fun a => emb (ts a)) =
    fusionColumn term F G J (raw.subst ts) (env.subst ts) (arg.subst ts) (pushed.subst ts)
      (depth.subst ts) (intermediate.subst ts) (result.subst ts) := by
  cases term <;> simp only [fusionColumn,matrixColumnReport,Bool.false_eq_true,if_false,if_true,
    impSubst,conjunctionSubst,programSubst,matrixFusionInputsSubst,sucSubst]

private theorem policySubst {α β : Type} (F G J : Program 3)
    (env arg pushed : OTerm α) (ts : α → OTerm β) :
    (fusionBoundPolicy F G J env arg pushed).subst (fun a => emb (ts a)) =
      fusionBoundPolicy F G J (env.subst ts) (arg.subst ts) (pushed.subst ts) := by
  unfold fusionBoundPolicy
  rw [allBlockSubst,liftedEmbedding]
  simp only [fusionBoundMatrix,columnSubst,boundTermSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem fusionBoundPolicyRename {α β : Type} (F G J : Program 3)
    (env arg pushed : OTerm α) (j : α → β) :
    (fusionBoundPolicy F G J env arg pushed).relabel j =
      fusionBoundPolicy F G J (env.relabel j) (arg.relabel j) (pushed.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (fusionBoundPolicy F G J env arg pushed).subst (fun a => emb (.var (j a))) = _
  rw [policySubst]
  simp only [← termRelabelAsSubst]

theorem fusionColumnRename {α β : Type} (term : Bool) (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α) (j : α → β) :
    (fusionColumn term F G J raw env arg pushed depth intermediate result).relabel j =
      fusionColumn term F G J (raw.relabel j) (env.relabel j) (arg.relabel j) (pushed.relabel j)
        (depth.relabel j) (intermediate.relabel j) (result.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (fusionColumn term F G J raw env arg pushed depth intermediate result).subst
    (fun a => emb (.var (j a))) = _
  rw [columnSubst]
  simp only [← termRelabelAsSubst]

private theorem clauseSubst {α β : Type} (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α) (ts : α → OTerm β) :
    (fusionClause F G J raw env arg pushed depth intermediate result).subst
      (fun a => emb (ts a)) =
    fusionClause F G J (raw.subst ts) (env.subst ts) (arg.subst ts) (pushed.subst ts)
      (depth.subst ts) (intermediate.subst ts) (result.subst ts) := by
  simp only [fusionClause,impSubst,conjunctionSubst,policySubst,columnSubst]

private theorem atRawSubst {α β : Type} (F G J : Program 3)
    (raw : OTerm α) (ts : α → OTerm β) :
    (fusionAtRaw F G J raw).subst (fun a => emb (ts a)) =
      fusionAtRaw F G J (raw.subst ts) := by
  unfold fusionAtRaw
  rw [allBlockSubst,liftedEmbedding]
  simp only [fusionMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem fusionAtRawRename {α β : Type} (F G J : Program 3)
    (raw : OTerm α) (j : α → β) :
    (fusionAtRaw F G J raw).relabel j = fusionAtRaw F G J (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (fusionAtRaw F G J raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem fusionBelowRawRename {α β : Type} (F G J : Program 3)
    (raw : OTerm α) (j : α → β) :
    (fusionBelowRaw F G J raw).relabel j = fusionBelowRaw F G J (raw.relabel j) := by
  unfold fusionBelowRaw
  rw [belowRename]
  unfold fusionPredicate
  rw [fusionAtRawRename]
  rfl

private theorem rawPredicateInstantiate {α : Type} (F G J : Program 3) (raw : OTerm α) :
    instantiate (fusionPredicate F G J) (emb raw) = fusionAtRaw F G J raw := by
  rw [fusionPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type} (F G J : Program 3) :
    lift (fusionPredicate F G J (α := α)) = fusionPredicate F G J (α := α ⊕ Fin 1) := by
  unfold lift fusionPredicate
  rw [fusionAtRawRename]
  rfl

private theorem matrixWitness {α : Type} (F G J : Program 3)
    (raw : OTerm α) (v : Fin 6 → OTerm α) :
    (fusionMatrix F G J raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    fusionClause F G J raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [fusionMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixFusionAtRawIntro (F G J : Program 3) (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 6 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (fusionClause F G J (raw.relabel j)
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))) :
    D B Γ (fusionAtRaw F G J raw) := by
  let β := α ⊕ Fin 6
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 6 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 6 Γ (fusionMatrix F G J raw) (step β j Δ v keep)

theorem exact_MatrixFusionAtRawUse (F G J : Program 3)
    (raw : OTerm α) (v : Fin 6 → OTerm α) (held : D B Γ (fusionAtRaw F G J raw)) :
    D B Γ (fusionClause F G J raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  obtain ⟨d⟩ := elimination B α 6 Γ (fusionMatrix F G J raw) (fun i => emb (v i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_MatrixFusionEarlierRaw (F G J : Program 3) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (fusionBelowRaw F G J raw)) : D B Γ (fusionAtRaw F G J child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (fusionPredicate F G J)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

theorem exact_MatrixFusionRawInduction (step : MatrixFusionStep) : MatrixFusion := by
  intro F G J B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := fusionPredicate F G J
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (fusionPredicate F G J (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (fusionAtRaw F G J (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step F G J B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (fusionPredicate F G J) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

private theorem policyWitness (F G J : Program 3) (env arg pushed : OTerm α) (v : Fin 5 → OTerm α) :
    (fusionBoundMatrix F G J env arg pushed).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    fusionColumn true F G J (boundTerm (v 1) (v 2)) env arg pushed (v 0) (v 3) (v 4) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [fusionBoundMatrix,columnSubst,boundTermSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem exact_MatrixFusionBoundIntro (F G J : Program 3) (env arg pushed : OTerm α)
    (rule : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 5 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (fusionColumn true F G J (boundTerm (v 1) (v 2))
        (env.relabel j) (arg.relabel j) (pushed.relabel j) (v 0) (v 3) (v 4))) :
    D B Γ (fusionBoundPolicy F G J env arg pushed) := by
  let β := α ⊕ Fin 5
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 5 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 5 Γ (fusionBoundMatrix F G J env arg pushed) (rule β j Δ v keep)

theorem exact_MatrixFusionBoundUse (F G J : Program 3) (env arg pushed : OTerm α)
    (v : Fin 5 → OTerm α) (policy : D B Γ (fusionBoundPolicy F G J env arg pushed)) :
    D B Γ (fusionColumn true F G J (boundTerm (v 1) (v 2)) env arg pushed (v 0) (v 3) (v 4)) := by
  obtain ⟨d⟩ := elimination B α 5 Γ (fusionBoundMatrix F G J env arg pushed) (fun i => emb (v i)) policy
  rw [policyWitness] at d
  exact ⟨d⟩

#print axioms exact_MatrixFusionBoundIntro
#print axioms exact_MatrixFusionBoundUse

#print axioms exact_MatrixFusionAtRawIntro
#print axioms exact_MatrixFusionAtRawUse
#print axioms exact_MatrixFusionEarlierRaw
#print axioms exact_MatrixFusionRawInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
