module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserScopeProofV2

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
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2

attribute [local irreducible] programGraph

private theorem unaryInputsSubst {α β : Type} (raw : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![raw] : Fin 1 → OTerm α) i).subst ts) = ![raw.subst ts] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem clauseSubst {α β : Type} (F : Program 3)
    (raw input depth decoded rawMapped scratchMapped : OTerm α) (ts : α → OTerm β) :
    (matrixScratchClause F raw input depth decoded rawMapped scratchMapped).subst
      (fun a => emb (ts a)) =
    matrixScratchClause F (raw.subst ts) (input.subst ts) (depth.subst ts) (decoded.subst ts)
      (rawMapped.subst ts) (scratchMapped.subst ts) := by
  simp only [matrixScratchClause,matrixScratchInputs,parserGraph,impSubst,conjunctionSubst,
    graph3,programSubst,consTermSubst,emptySubst,unaryInputsSubst,sucSubst]

private theorem atRawSubst {α β : Type} (F : Program 3)
    (raw : OTerm α) (ts : α → OTerm β) :
    (matrixScratchAtRaw F raw).subst (fun a => emb (ts a)) =
      matrixScratchAtRaw F (raw.subst ts) := by
  unfold matrixScratchAtRaw
  rw [allBlockSubst,liftedEmbedding]
  simp only [matrixScratchMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem matrixScratchAtRawRename {α β : Type} (F : Program 3)
    (raw : OTerm α) (j : α → β) :
    (matrixScratchAtRaw F raw).relabel j = matrixScratchAtRaw F (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (matrixScratchAtRaw F raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem matrixScratchBelowRawRename {α β : Type} (F : Program 3)
    (raw : OTerm α) (j : α → β) :
    (matrixScratchBelowRaw F raw).relabel j = matrixScratchBelowRaw F (raw.relabel j) := by
  unfold matrixScratchBelowRaw
  rw [belowRename]
  unfold matrixScratchPredicate
  rw [matrixScratchAtRawRename]
  rfl

private theorem rawPredicateInstantiate {α : Type} (F : Program 3) (raw : OTerm α) :
    instantiate (matrixScratchPredicate F) (emb raw) = matrixScratchAtRaw F raw := by
  rw [matrixScratchPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type} (F : Program 3) :
    lift (matrixScratchPredicate F (α := α)) = matrixScratchPredicate F (α := α ⊕ Fin 1) := by
  unfold lift matrixScratchPredicate
  rw [matrixScratchAtRawRename]
  rfl

private theorem matrixWitness {α : Type} (F : Program 3)
    (raw : OTerm α) (v : Fin 5 → OTerm α) :
    (matrixScratchMatrix F raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    matrixScratchClause F raw (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [matrixScratchMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixScratchAtRawIntro (F : Program 3) (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 5 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixScratchClause F (raw.relabel j)
        (v 0) (v 1) (v 2) (v 3) (v 4))) :
    D B Γ (matrixScratchAtRaw F raw) := by
  let β := α ⊕ Fin 5
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 5 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 5 Γ (matrixScratchMatrix F raw) (step β j Δ v keep)

theorem exact_MatrixScratchAtRawUse (F : Program 3)
    (raw : OTerm α) (v : Fin 5 → OTerm α) (held : D B Γ (matrixScratchAtRaw F raw)) :
    D B Γ (matrixScratchClause F raw (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  obtain ⟨d⟩ := elimination B α 5 Γ (matrixScratchMatrix F raw) (fun i => emb (v i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_MatrixScratchEarlierRaw (F : Program 3) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (matrixScratchBelowRaw F raw)) : D B Γ (matrixScratchAtRaw F child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (matrixScratchPredicate F)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

theorem exact_MatrixScratchRawInduction (step : MatrixScratchParserStep) : MatrixScratchParserInduction := by
  intro F B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := matrixScratchPredicate F
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (matrixScratchPredicate F (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (matrixScratchAtRaw F (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step F B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (matrixScratchPredicate F) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

#print axioms exact_MatrixScratchAtRawIntro
#print axioms exact_MatrixScratchAtRawUse
#print axioms exact_MatrixScratchEarlierRaw
#print axioms exact_MatrixScratchRawInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserScopeProofV2
