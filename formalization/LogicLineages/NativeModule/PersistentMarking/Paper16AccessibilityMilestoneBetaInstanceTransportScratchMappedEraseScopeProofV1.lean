module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1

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
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1

attribute [local irreducible] programGraph

private theorem clauseSubst {α β : Type} (F : Program 3)
    (raw arg depth needle code rest mappedRaw mappedNeedle mappedRest rebuilt : OTerm α)
    (ts : α → OTerm β) :
    (mappedEraseClause F raw arg depth needle code rest mappedRaw mappedNeedle mappedRest rebuilt).subst
      (fun a => emb (ts a)) =
    mappedEraseClause F (raw.subst ts) (arg.subst ts) (depth.subst ts) (needle.subst ts)
      (code.subst ts) (rest.subst ts) (mappedRaw.subst ts) (mappedNeedle.subst ts)
      (mappedRest.subst ts) (rebuilt.subst ts) := by
  simp only [mappedEraseClause,mappedEraseReports,scratchEraseHit,impSubst,conjunctionSubst,
    graph2,graph3,consGraph,programSubst,consTermSubst,emptySubst,sucSubst,zSubst]

private theorem atRawSubst {α β : Type} (F : Program 3)
    (raw : OTerm α) (ts : α → OTerm β) :
    (mappedEraseAtRaw F raw).subst (fun a => emb (ts a)) =
      mappedEraseAtRaw F (raw.subst ts) := by
  unfold mappedEraseAtRaw
  rw [allBlockSubst,liftedEmbedding]
  simp only [mappedEraseMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem mappedEraseAtRawRename {α β : Type} (F : Program 3)
    (raw : OTerm α) (j : α → β) :
    (mappedEraseAtRaw F raw).relabel j = mappedEraseAtRaw F (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (mappedEraseAtRaw F raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem mappedEraseBelowRawRename {α β : Type} (F : Program 3)
    (raw : OTerm α) (j : α → β) :
    (mappedEraseBelowRaw F raw).relabel j = mappedEraseBelowRaw F (raw.relabel j) := by
  unfold mappedEraseBelowRaw
  rw [belowRename]
  unfold mappedErasePredicate
  rw [mappedEraseAtRawRename]
  rfl

private theorem rawPredicateInstantiate {α : Type} (F : Program 3) (raw : OTerm α) :
    instantiate (mappedErasePredicate F) (emb raw) = mappedEraseAtRaw F raw := by
  rw [mappedErasePredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type} (F : Program 3) :
    lift (mappedErasePredicate F (α := α)) = mappedErasePredicate F (α := α ⊕ Fin 1) := by
  unfold lift mappedErasePredicate
  rw [mappedEraseAtRawRename]
  rfl

private theorem matrixWitness {α : Type} (F : Program 3)
    (raw : OTerm α) (v : Fin 9 → OTerm α) :
    (mappedEraseMatrix F raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    mappedEraseClause F raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [mappedEraseMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MappedEraseAtRawIntro (F : Program 3) (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 9 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (mappedEraseClause F (raw.relabel j)
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))) :
    D B Γ (mappedEraseAtRaw F raw) := by
  let β := α ⊕ Fin 9
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 9 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 9 Γ (mappedEraseMatrix F raw) (step β j Δ v keep)

theorem exact_MappedEraseAtRawUse (F : Program 3)
    (raw : OTerm α) (v : Fin 9 → OTerm α) (held : D B Γ (mappedEraseAtRaw F raw)) :
    D B Γ (mappedEraseClause F raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) := by
  obtain ⟨d⟩ := elimination B α 9 Γ (mappedEraseMatrix F raw) (fun i => emb (v i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_MappedEraseEarlierRaw (F : Program 3) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (mappedEraseBelowRaw F raw)) : D B Γ (mappedEraseAtRaw F child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (mappedErasePredicate F)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

theorem exact_MappedEraseRawInduction (step : ScratchMappedEraseStep) : ScratchMappedErase := by
  intro F B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := mappedErasePredicate F
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (mappedErasePredicate F (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (mappedEraseAtRaw F (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step F B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (mappedErasePredicate F) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

#print axioms exact_MappedEraseAtRawIntro
#print axioms exact_MappedEraseAtRawUse
#print axioms exact_MappedEraseEarlierRaw
#print axioms exact_MappedEraseRawInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1
