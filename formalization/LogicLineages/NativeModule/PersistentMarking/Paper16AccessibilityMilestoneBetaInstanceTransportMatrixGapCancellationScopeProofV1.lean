module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTermSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

attribute [local irreducible] programGraph

private theorem termSubst {α β : Type} (H : Program 2)
    (raw arg amount cutoff position raised expected : OTerm α) (ts : α → OTerm β) :
    (cancellationTerm H raw arg amount cutoff position raised expected).subst (fun a => emb (ts a)) =
      cancellationTerm H (raw.subst ts) (arg.subst ts) (amount.subst ts) (cutoff.subst ts) (position.subst ts)
        (raised.subst ts) (expected.subst ts) := by
  simp only [cancellationTerm,impSubst,conjunctionSubst,graph3,programSubst,
    consTermSubst,emptySubst,sucSubst,addSubst,gapBounds,orderSubst]

private theorem argsSubst {α β : Type} (H : Program 2)
    (raw arg amount cutoff position raised expected : OTerm α) (ts : α → OTerm β) :
    (cancellationArgs H raw arg amount cutoff position raised expected).subst (fun a => emb (ts a)) =
      cancellationArgs H (raw.subst ts) (arg.subst ts) (amount.subst ts) (cutoff.subst ts) (position.subst ts)
        (raised.subst ts) (expected.subst ts) := by
  simp only [cancellationArgs,impSubst,conjunctionSubst,graph3,programSubst,
    consTermSubst,emptySubst,sucSubst,addSubst,gapBounds,orderSubst]

private theorem atRawSubst {α β : Type} (H : Program 2)
    (raw : OTerm α) (ts : α → OTerm β) :
    (cancellationAtRaw H raw).subst (fun a => emb (ts a)) =
      cancellationAtRaw H (raw.subst ts) := by
  unfold cancellationAtRaw
  rw [allBlockSubst,liftedEmbedding]
  simp only [cancellationMatrix,conjunctionSubst,termSubst,argsSubst,
    liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem cancellationAtRawRename {α β : Type} (H : Program 2)
    (raw : OTerm α) (j : α → β) :
    (cancellationAtRaw H raw).relabel j = cancellationAtRaw H (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (cancellationAtRaw H raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem cancellationBelowRawRename {α β : Type} (H : Program 2)
    (raw : OTerm α) (j : α → β) :
    (cancellationBelowRaw H raw).relabel j = cancellationBelowRaw H (raw.relabel j) := by
  unfold cancellationBelowRaw
  rw [belowRename]
  unfold cancellationPredicate
  rw [cancellationAtRawRename]
  rfl

private theorem rawPredicateInstantiate {α : Type} (H : Program 2) (raw : OTerm α) :
    instantiate (cancellationPredicate H) (emb raw) = cancellationAtRaw H raw := by
  rw [cancellationPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type} (H : Program 2) :
    lift (cancellationPredicate H (α := α)) = cancellationPredicate H (α := α ⊕ Fin 1) := by
  unfold lift cancellationPredicate
  rw [cancellationAtRawRename]
  rfl

private theorem matrixWitness {α : Type} (H : Program 2)
    (raw arg amount cutoff position raised expected : OTerm α) :
    (cancellationMatrix H raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![arg,amount,cutoff,position,raised,expected] i))) =
    cancellationTerm H raw arg amount cutoff position raised expected ⊓
      cancellationArgs H raw arg amount cutoff position raised expected := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (![arg,amount,cutoff,position,raised,expected] i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![arg,amount,cutoff,position,raised,expected] a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [cancellationMatrix,conjunctionSubst,termSubst,argsSubst,
    witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  all_goals rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_CancellationAtRawIntro (H : Program 2) (raw : OTerm α)
    (term : ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (arg amount cutoff position raised expected : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (cancellationTerm H (raw.relabel j) arg amount cutoff position raised expected))
    (args : ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (arg amount cutoff position raised expected : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (cancellationArgs H (raw.relabel j) arg amount cutoff position raised expected)) :
    D B Γ (cancellationAtRaw H raw) := by
  let β := α ⊕ Fin 6
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let arg : OTerm β := .var (.inr 0)
  let amount : OTerm β := .var (.inr 1)
  let cutoff : OTerm β := .var (.inr 2)
  let position : OTerm β := .var (.inr 3)
  let raised : OTerm β := .var (.inr 4)
  let expected : OTerm β := .var (.inr 5)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  obtain ⟨t⟩ := term β j Δ arg amount cutoff position raised expected keep
  obtain ⟨a⟩ := args β j Δ arg amount cutoff position raised expected keep
  exact introduction B α 6 Γ (cancellationMatrix H raw) ⟨Derivation.conjunctionIntroduction t a⟩

theorem exact_CancellationAtRawUse (H : Program 2)
    (raw arg amount cutoff position raised expected : OTerm α) (held : D B Γ (cancellationAtRaw H raw)) :
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected ⊓
      cancellationArgs H raw arg amount cutoff position raised expected) := by
  obtain ⟨d⟩ := elimination B α 6 Γ (cancellationMatrix H raw)
    (fun i => emb (![arg,amount,cutoff,position,raised,expected] i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_CancellationEarlierRaw (H : Program 2) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (cancellationBelowRaw H raw)) : D B Γ (cancellationAtRaw H child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (cancellationPredicate H)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

/-- The bound on the child raw code is discharged by the original
calculus. The scoped step is supplied by literal constructor cases. -/
theorem exact_CancellationRawInduction (step : MatrixGapCancellationStep) : MatrixGapCancellation := by
  intro H B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := cancellationPredicate H
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (cancellationPredicate H (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (cancellationAtRaw H (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step H B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (cancellationPredicate H) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

#print axioms exact_CancellationAtRawIntro
#print axioms exact_CancellationAtRawUse
#print axioms exact_CancellationEarlierRaw
#print axioms exact_CancellationRawInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
