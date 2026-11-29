module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Origin of a constructor child at the actual finite least selector. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor literal predOne)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesChildTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem typedLeastReport (L : Program 3) (ty : Nat) (ctx seed v : OTerm α)
    (r : Nonempty (Derivation B Γ (programGraph (typedChildLeast L ty) v ![ctx,seed]))) :
    Nonempty (Derivation B Γ (programGraph L v ![ctx,numeral ty,seed])) := by
  apply compositionRecover L ![.projection 0,literal 2 ty,.projection 1] v
    ![ctx,seed] ![ctx,numeral ty,seed] r
  intro i
  exact Fin.cases (projectionValue 0 ![ctx,seed])
    (Fin.cases (literalGraph ty ![ctx,seed])
      (Fin.cases (projectionValue 1 ![ctx,seed]) (fun j => Fin.elim0 j))) i

private theorem typedAddressReport (L : Program 3) (ty : Nat) (ctx seed k : OTerm α)
    (r : Nonempty (Derivation B Γ (programGraph (typedChildLeast L ty) (suc k) ![ctx,seed]))) :
    Nonempty (Derivation B Γ
      (programGraph (typedChildAddress L ty) (addressTerm ctx (numeral ty) k) ![ctx,seed])) := by
  let xs : Fin 2 → OTerm α := ![ctx,seed]
  let t := typedChildLeast L ty
  have pred : Nonempty (Derivation B Γ (programGraph predOne k ![suc k])) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have emitted : Nonempty (Derivation B Γ (programGraph (afterPredecessor t) k xs)) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro i
    obtain rfl := Fin.eq_zero i
    exact r
  apply compositionValue addressEmitter ![.projection 0,literal 2 ty,afterPredecessor t]
    (addressTerm ctx (numeral ty) k) xs ![ctx,numeral ty,k] (addressGraph ctx (numeral ty) k)
  intro i
  exact Fin.cases (projectionValue 0 xs)
    (Fin.cases (literalGraph ty xs) (Fin.cases emitted (fun j => Fin.elim0 j))) i

theorem exact_ConstructorChildAddressCases : ConstructorChildAddressCases := by
  intro L types
  induction types with
  | nil =>
    intro B α Γ ctx seed a goal h _
    have invalid := valueUnique (constantZero 2) (suc a) z ![ctx,seed] h (constantZeroValue ![ctx,seed])
    obtain ⟨bad⟩ := invalid
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  | cons ty more ih =>
    intro B α Γ ctx seed a goal h use
    apply optionGraphCases (typedChildLeast L ty) ![ctx,seed] goal
    · intro β j Δ keep missing
      rw [binaryInputsRename] at missing
      have held := renameInto h j Δ keep
      simp only [programRename,sucRelabel,binaryInputsRename] at held
      let c := ctx.relabel j
      let s := seed.relabel j
      let q := a.relabel j
      have fromTail := zeroBranchElim (typedChildLeast L ty) (childAddress L more)
        (typedChildAddress L ty) (suc q) ![c,s] missing held
      apply ih B β Δ c s q (goal.relabel j) fromTail
      intro γ k Ω τ raw member stay least address
      rw [formulaRelabelComposition]
      simp only [c,s,q,Term.relabel_relabel] at least address
      apply use γ (k ∘ j) Ω τ raw (List.mem_cons_of_mem _ member) _ least address
      intro φ hφ
      simpa only [formulaRelabelComposition] using stay (φ.relabel j) (keep φ hφ)
    · intro β j Δ raw keep picked
      rw [binaryInputsRename] at picked
      have held := renameInto h j Δ keep
      simp only [programRename,sucRelabel,binaryInputsRename] at held
      let c := ctx.relabel j
      let s := seed.relabel j
      let q := a.relabel j
      have output := successorBranchElim (typedChildLeast L ty) (childAddress L more)
        (typedChildAddress L ty) (suc q) raw ![c,s] picked held
      have exactOutput := typedAddressReport L ty c s raw picked
      exact use β j Δ ty raw List.mem_cons_self keep
        (typedLeastReport L ty c s (suc raw) picked)
        (valueUnique (typedChildAddress L ty) (suc q) (addressTerm c (numeral ty) raw) ![c,s] output exactOutput)

#print axioms exact_ConstructorChildAddressCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1
