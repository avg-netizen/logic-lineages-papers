module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowTypeApplicationRuleChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBinderTransportSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalBinderTransportSyntaxProof (formulaRelabel rename)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm graph)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (formula accepts)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowTypeApplicationRuleChecks (exact_ApplicationElimination)
open Paper16AccessibilityMilestoneOptionApplicationV2 (candidateAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR computableRename)

attribute [local irreducible] programGraph

private theorem applyComputable (i : Program 1) (L : Program 3) (fn arg : Program 5)
    (σ τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α) (out : OTerm α)
    (app : Nonempty (Derivation B Γ (programGraph (checkSelectApply i L fn arg) (suc z) xs)))
    (result : Nonempty (Derivation B Γ (programGraph (selectApply L fn arg) out xs)))
    (left : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (programGraph fn q (fun k => (xs k).relabel j))) →
      Nonempty (Derivation B Δ (formula (applicationGuard i L) (formulaType (.arrow σ τ)) q)))
    (right : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (programGraph arg q (fun k => (xs k).relabel j))) →
      Nonempty (Derivation B Δ (formula (applicationGuard i L) (formulaType σ) q))) :
    Nonempty (Derivation B Γ (formula (applicationGuard i L) (formulaType τ) out)) := by
  let guard := applicationGuard i L
  apply programCompositionCases (candidateAddress L) ![fn,arg] out xs
    (formula guard (formulaType τ) out) result
  intro β j tape Δ keep _ fields
  rw [computableRename]
  let values : Fin 3 → OTerm β := ![tape 0,tape 1,out.relabel j]
  let arguments : Fin 3 → Program 5 := ![fn,arg,selectApply L fn arg]
  let ys := fun k => (xs k).relabel j
  have actual := renameInto app j Δ keep
  simp only [programRename,sucRelabel,zRelabel] at actual
  have result' := renameInto result j Δ keep
  rw [programRename] at result'
  have inFn : Nonempty (Derivation B Δ (programGraph fn (tape 0) ys)) := fields 0
  have inArg : Nonempty (Derivation B Δ (programGraph arg (tape 1) ys)) := fields 1
  have accepted := compositionRecover guard arguments (suc z) ys values actual (fun k =>
    Fin.cases inFn (Fin.cases inArg (Fin.cases result' (fun t => Fin.elim0 t))) k)
  have appl : Nonempty (Derivation B Δ (accepts guard (tape 0) (tape 1) (out.relabel j))) := by
    simpa only [accepts,programGraph,graph] using accepted
  exact exact_ApplicationElimination B guard (formulaType σ) (formulaType τ) β Δ
    (tape 0) (tape 1) (out.relabel j) (left β j Δ _ keep inFn) appl (right β j Δ _ keep inArg)

private theorem formulaIdentity {L : Language} {α : Type} (f : L.Formula α) :
    f.relabel id = f := by
  rw [formulaRelabel,rename]
  have identityMap (n : Nat) : (Sum.map id id : α ⊕ Fin n → α ⊕ Fin n) = id := by
    funext j
    cases j <;> rfl
  simp only [identityMap,Term.relabel_id]
  exact BoundedFormula.mapTermRel_id_id_id f

theorem exact_SelectChainComputable : SelectChainComputable := by
  intro i L fn args
  induction args generalizing fn with
  | nil =>
    intro result B α Γ xs out held run left _
    apply left α id Γ out
    · intro f found
      simpa only [formulaIdentity] using found
    · simpa only [selectResult,Term.relabel_id] using run
  | cons pair rest ih =>
    obtain ⟨σ,arg⟩ := pair
    intro result B α Γ xs out held run left right
    let next := selectApply L fn arg
    have both := conjunctionRecover (checkSelectApply i L fn arg) (selectRun i L next rest) xs held
    apply ih next result B α Γ xs out (andR both) run
    · intro β j Δ value keep nextOutput
      let ys := fun k => (xs k).relabel j
      have test := renameInto (andL both) j Δ keep
      simp only [programRename,sucRelabel,zRelabel] at test
      apply applyComputable i L fn arg σ (selectArrow result rest) B β Δ ys value test nextOutput
      · intro γ k Θ q keep' outFn
        apply left γ (k ∘ j) Θ q
        · intro f found
          simpa only [ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition]
            using keep' (f.relabel j) (keep f found)
        · simpa only [ys,Term.relabel_relabel] using outFn
      · intro γ k Θ q keep' outArg
        apply right σ arg List.mem_cons_self γ (k ∘ j) Θ q
        · intro f found
          simpa only [ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition]
            using keep' (f.relabel j) (keep f found)
        · simpa only [ys,Term.relabel_relabel] using outArg
    · intro ρ code listed β j Δ value keep report
      exact right ρ code (List.mem_cons_of_mem _ listed) β j Δ value keep report

#print axioms exact_SelectChainComputable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainProofV1
