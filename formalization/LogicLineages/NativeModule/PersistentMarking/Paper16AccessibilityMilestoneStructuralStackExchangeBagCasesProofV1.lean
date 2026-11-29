module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Actual bag acceptance opens both original sparse parser runs.
Frozen target SHA-256 `56d1c33a386aed10a04b32344036d481792161620e8b5109916258c96ca9e4e8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero branch)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeAtomsOpenProofV1 (exact_RawExchangeBagReports)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parserRun (i : Fin 2) (out : OTerm α) (xs : Fin 2 → OTerm α)
    (held : G B Γ parser out ![xs i]) : G B Γ (rawBagParser i) out xs := by
  apply compositionValue parser (fun _ : Fin 1 => .projection i) out xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem positiveOrEmpty (a b : OTerm α) (left : Option (OTerm α))
    (held : G B Γ rawExchangeBag (suc z) ![a,b]) :
    (match left with
      | none => G B Γ parser z ![a]
      | some x => G B Γ parser (suc x) ![a] ∧ G B Γ parser z ![b]) →
    Nonempty (Derivation B Γ ⊥) := by
  intro reject
  let xs : Fin 2 → OTerm α := ![a,b]
  let core : Program 2 := .composition permutation ![rawBagPayload 0,rawBagPayload 1]
  have stops : G B Γ (constantZero 2) (suc z) xs := by
    cases left with
    | none =>
      exact zeroBranchElim (rawBagParser 0) (constantZero 2) (branch (rawBagParser 1) (constantZero 2) core)
        (suc z) xs (parserRun 0 z xs reject) held
    | some x =>
      have right := successorBranchElim (rawBagParser 0) (constantZero 2)
        (branch (rawBagParser 1) (constantZero 2) core) (suc z) x xs
        (parserRun 0 (suc x) xs reject.1) held
      exact zeroBranchElim (rawBagParser 1) (constantZero 2) core (suc z) xs
        (parserRun 1 z xs reject.2) right
  obtain ⟨e⟩ := valueUnique (constantZero 2) (suc z) z xs stops (constantZeroValue xs)
  exact ⟨sucNeZeroApply e⟩

theorem exact_OpenRawExchangeBagCases : OpenRawExchangeBagCases := by
  intro B α Γ a b goal held use
  apply optionGraphCases parser ![a] goal
  · intro β j Δ keep zero
    simp only [oneRename] at zero
    have old := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at old
    exact (positiveOrEmpty (a.relabel j) (b.relabel j) none old zero).map Derivation.explosion
  · intro β j Δ da keep left
    simp only [oneRename] at left
    apply optionGraphCases parser ![b.relabel j] (goal.relabel j)
    · intro γ k Ω stay zero
      let m := k ∘ j
      have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ Ω := by
        rw [show m = k ∘ j from rfl,← formulaRelabelComposition]
        exact stay _ (keep p hp)
      have old := renameInto held m Ω retain
      have la := renameInto left k Ω stay
      simp only [oneRename,Term.relabel_relabel] at zero
      simp only [programRename,oneRename,sucRelabel,Term.relabel_relabel] at la
      simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at old
      exact (positiveOrEmpty (a.relabel m) (b.relabel m) (some (da.relabel k))
        old ⟨la,zero⟩).map Derivation.explosion
    · intro γ k Ω db stay right
      let m := k ∘ j
      have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ Ω := by
        rw [show m = k ∘ j from rfl,← formulaRelabelComposition]
        exact stay _ (keep p hp)
      have old := renameInto held m Ω retain
      have la := renameInto left k Ω stay
      simp only [oneRename,Term.relabel_relabel] at right
      simp only [programRename,oneRename,sucRelabel,Term.relabel_relabel] at la
      simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at old
      have count := (exact_RawExchangeBagReports B γ Ω (a.relabel m) (b.relabel m)
        (da.relabel k) db la right).mp old
      rw [formulaRelabelComposition]
      exact use γ m Ω (da.relabel k) db retain la right count

#print axioms exact_OpenRawExchangeBagCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1
