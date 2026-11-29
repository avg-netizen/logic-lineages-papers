module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationScopeProofV1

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
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1

attribute [local irreducible] programGraph

private theorem clauseSubst {α β : Type} (F : Program 3)
    (left right arg depth mappedLeft mappedRight : OTerm α) (ts : α → OTerm β) :
    (mappedPermutationClause F left right arg depth mappedLeft mappedRight).subst
      (fun a => emb (ts a)) =
    mappedPermutationClause F (left.subst ts) (right.subst ts) (arg.subst ts) (depth.subst ts)
      (mappedLeft.subst ts) (mappedRight.subst ts) := by
  simp only [mappedPermutationClause,mappedPermutationReports,impSubst,conjunctionSubst,
    graph2,graph3,programSubst,consTermSubst,emptySubst,sucSubst,zSubst]

private theorem atRawSubst {α β : Type} (F : Program 3)
    (raw : OTerm α) (ts : α → OTerm β) :
    (mappedPermutationAtRaw F raw).subst (fun a => emb (ts a)) =
      mappedPermutationAtRaw F (raw.subst ts) := by
  unfold mappedPermutationAtRaw
  rw [allBlockSubst,liftedEmbedding]
  simp only [mappedPermutationMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem mappedPermutationAtRawRename {α β : Type} (F : Program 3)
    (raw : OTerm α) (j : α → β) :
    (mappedPermutationAtRaw F raw).relabel j = mappedPermutationAtRaw F (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (mappedPermutationAtRaw F raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem mappedPermutationBelowRawRename {α β : Type} (F : Program 3)
    (raw : OTerm α) (j : α → β) :
    (mappedPermutationBelowRaw F raw).relabel j = mappedPermutationBelowRaw F (raw.relabel j) := by
  unfold mappedPermutationBelowRaw
  rw [belowRename]
  unfold mappedPermutationPredicate
  rw [mappedPermutationAtRawRename]
  rfl

private theorem rawPredicateInstantiate {α : Type} (F : Program 3) (raw : OTerm α) :
    instantiate (mappedPermutationPredicate F) (emb raw) = mappedPermutationAtRaw F raw := by
  rw [mappedPermutationPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type} (F : Program 3) :
    lift (mappedPermutationPredicate F (α := α)) = mappedPermutationPredicate F (α := α ⊕ Fin 1) := by
  unfold lift mappedPermutationPredicate
  rw [mappedPermutationAtRawRename]
  rfl

private theorem matrixWitness {α : Type} (F : Program 3)
    (raw : OTerm α) (v : Fin 5 → OTerm α) :
    (mappedPermutationMatrix F raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    mappedPermutationClause F raw (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [mappedPermutationMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MappedPermutationAtRawIntro (F : Program 3) (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 5 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (mappedPermutationClause F (raw.relabel j)
        (v 0) (v 1) (v 2) (v 3) (v 4))) :
    D B Γ (mappedPermutationAtRaw F raw) := by
  let β := α ⊕ Fin 5
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 5 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 5 Γ (mappedPermutationMatrix F raw) (step β j Δ v keep)

theorem exact_MappedPermutationAtRawUse (F : Program 3)
    (raw : OTerm α) (v : Fin 5 → OTerm α) (held : D B Γ (mappedPermutationAtRaw F raw)) :
    D B Γ (mappedPermutationClause F raw (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  obtain ⟨d⟩ := elimination B α 5 Γ (mappedPermutationMatrix F raw) (fun i => emb (v i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_MappedPermutationEarlierRaw (F : Program 3) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (mappedPermutationBelowRaw F raw)) : D B Γ (mappedPermutationAtRaw F child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (mappedPermutationPredicate F)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

theorem exact_MappedPermutationRawInduction (step : ScratchMappedPermutationStep) : ScratchMappedPermutationInduction := by
  intro F B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := mappedPermutationPredicate F
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (mappedPermutationPredicate F (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (mappedPermutationAtRaw F (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step F B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (mappedPermutationPredicate F) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

#print axioms exact_MappedPermutationAtRawIntro
#print axioms exact_MappedPermutationAtRawUse
#print axioms exact_MappedPermutationEarlierRaw
#print axioms exact_MappedPermutationRawInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationScopeProofV1
