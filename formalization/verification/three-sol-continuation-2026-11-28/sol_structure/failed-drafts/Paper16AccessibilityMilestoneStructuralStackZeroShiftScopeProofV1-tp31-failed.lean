module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Use both original matrix columns inside one strong induction formula.
Frozen target SHA-256 `f7a2489d265292e4aff26bc0d015c14efd0572de81bb4bfdc2c5be958332ad24`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst zSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (matrixFusionInputsSubst)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (p : Formula α) :=
  Nonempty (Derivation B Γ p)

private theorem oneTapeSubst {β : Type} (raw : OTerm α) (tape : α → OTerm β) :
    (fun i : Fin 1 => ((![raw] : Fin 1 → OTerm α) i).subst tape) = ![raw.subst tape] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem columnsSubst {β : Type} (T A : Program 1) (cutoff raw : OTerm α)
    (ts : α → OTerm β) :
    (zeroColumns T A cutoff raw).subst (fun a => emb (ts a)) =
      zeroColumns T A (cutoff.subst ts) (raw.subst ts) := by
  simp only [zeroColumns,valid,zeroTerm,zeroArgs,conjunctionSubst,impSubst,programSubst,
    oneTapeSubst,matrixFusionInputsSubst,sucSubst,zSubst]

private theorem atRawSubst {β : Type} (T A : Program 1) (raw : OTerm α) (ts : α → OTerm β) :
    (zeroAtRaw T A raw).subst (fun a => emb (ts a)) = zeroAtRaw T A (raw.subst ts) := by
  unfold zeroAtRaw
  rw [allBlockSubst,liftedEmbedding]
  simp only [zeroMatrix,columnsSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem zeroAtRawRename {β : Type} (T A : Program 1) (raw : OTerm α) (j : α → β) :
    (zeroAtRaw T A raw).relabel j = zeroAtRaw T A (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (zeroAtRaw T A raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem zeroEarlierRename {β : Type} (T A : Program 1) (raw : OTerm α) (j : α → β) :
    (zeroEarlier T A raw).relabel j = zeroEarlier T A (raw.relabel j) := by
  unfold zeroEarlier
  rw [belowRename]
  unfold zeroPredicate
  rw [zeroAtRawRename]
  rfl

private theorem rawInstantiate (T A : Program 1) (raw : OTerm α) :
    instantiate (zeroPredicate T A) (emb raw) = zeroAtRaw T A raw := by
  rw [zeroPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem predicateLift (T A : Program 1) :
    lift (zeroPredicate T A (α := α)) = zeroPredicate T A (α := α ⊕ Fin 1) := by
  unfold lift zeroPredicate
  rw [zeroAtRawRename]
  rfl

private theorem matrixWitness (T A : Program 1) (raw cutoff : OTerm α) :
    (zeroMatrix T A raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb cutoff)) =
    zeroColumns T A cutoff raw := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb cutoff) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => cutoff) a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [zeroMatrix,columnsSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem exact_ZeroScopeIntro (T A : Program 1) (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cutoff : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (zeroColumns T A cutoff (raw.relabel j))) :
    D B Γ (zeroAtRaw T A raw) := by
  let β := α ⊕ Fin 1
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let cutoff : OTerm β := .var (.inr 0)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f h => List.mem_map.mpr ⟨f,h,rfl⟩
  exact introduction B α 1 Γ (zeroMatrix T A raw) (step β j Δ cutoff keep)

theorem exact_ZeroAtCutoff (T A : Program 1) (raw cutoff : OTerm α)
    (held : D B Γ (zeroAtRaw T A raw)) :
    D B Γ (zeroColumns T A cutoff raw) := by
  obtain ⟨d⟩ := elimination B α 1 Γ (zeroMatrix T A raw) (fun _ => emb cutoff) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_ZeroAtEarlier (T A : Program 1) (raw child cutoff : OTerm α)
    (early : D B Γ (ltF child raw)) (held : D B Γ (zeroEarlier T A raw)) :
    D B Γ (zeroColumns T A cutoff child) := by
  obtain ⟨forever⟩ := held
  obtain ⟨less⟩ := early
  have use := Derivation.universalElimination (emb child) forever
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (zeroPredicate T A)) (emb child)) at use
  rw [belowElimSyntax,rawInstantiate] at use
  exact exact_ZeroAtCutoff T A child cutoff ⟨Derivation.implicationElimination use less⟩

theorem exact_ZeroStrongInduction (step : ZeroShiftGuardStep)
    (Ann Ty Head Arrow : Program 1) (raw : OTerm α) :
    D B Γ (zeroAtRaw (termGuard Ann Ty Head Arrow) (argsGuard Ann Ty Head Arrow) raw) := by
  let T := termGuard Ann Ty Head Arrow
  let A := argsGuard Ann Ty Head Arrow
  let motive : Formula (α ⊕ Fin 1) := zeroPredicate T A
  have localStep : D B (below (lift motive) (.var (.inr 0)) :: Γ.map weaken) motive := by
    change D B (below (lift (zeroPredicate T A (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (zeroAtRaw T A (.var (.inr 0)))
    rw [predicateLift]
    exact step Ann Ty Head Arrow B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (zeroPredicate T A) (emb raw)) at here
  rw [rawInstantiate] at here
  exact ⟨here⟩

#print axioms exact_ZeroScopeIntro
#print axioms exact_ZeroAtCutoff
#print axioms exact_ZeroAtEarlier
#print axioms exact_ZeroStrongInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftScopeProofV1
