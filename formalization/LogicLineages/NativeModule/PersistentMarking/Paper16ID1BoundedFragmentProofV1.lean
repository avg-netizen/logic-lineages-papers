module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedFragmentProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryDecompositionTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1TranslationShapeTargetsV1 Paper16ID1TranslationShapeProofV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1BoundedTruthBaseProofV1
open Paper16ID1ControlledBaseProofV1

theorem small_parameters_fragment (Omega : Ordinal.{0}) (p : InfFormula)
    (small : ∀ a ∈ parameters p, a < Omega) : OmegaFragment Omega p := by
  induction p with
  | literal b => trivial
  | member a n positive =>
    have bound : a < Omega := small a (Set.mem_singleton _)
    cases positive
    · exact bound
    · exact bound.le
  | conjunction p q ihp ihq =>
    exact ⟨ihp (fun a ha => small a (Or.inl ha)), ihq (fun a ha => small a (Or.inr ha))⟩
  | disjunction p q ihp ihq =>
    exact ⟨ihp (fun a ha => small a (Or.inl ha)), ihq (fun a ha => small a (Or.inr ha))⟩
  | universal f ih => exact fun n => ih n (fun a ha => small a ⟨n, ha⟩)
  | existential f ih => exact fun n => ih n (fun a ha => small a ⟨n, ha⟩)

theorem cut_rank_fragment (Omega : Ordinal.{0}) (p : InfFormula) (bound : rank p < Omega) :
    OmegaFragment Omega p ∧ OmegaFragment Omega (dual p) := by
  have small : ∀ a ∈ parameters p, a < Omega := fun a ha => (exact_ParameterRankBound p a ha).trans_lt bound
  exact ⟨small_parameters_fragment Omega p small, small_parameters_fragment Omega (dual p) (by
    rw [parameters_dual]; exact small)⟩

theorem translation_parameters_small {α : Type} {n : Nat} (phi : language.BoundedFormula α n)
    (Omega b : Ordinal.{0}) (below : b < Omega) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool) :
    ∀ a ∈ parameters (translate b v phi xs positive), a < Omega := by
  rw [exact_TranslationParameters]
  split
  · intro a ha; have equal : a = b := ha; simpa only [equal] using below
  · intro a ha; exact False.elim ha

theorem translation_fragment_small {α : Type} {n : Nat} (phi : language.BoundedFormula α n)
    (Omega b : Ordinal.{0}) (below : b < Omega) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool) :
    OmegaFragment Omega (translate b v phi xs positive) :=
  small_parameters_fragment Omega _ (translation_parameters_small phi Omega b below v xs positive)

theorem fragment_child (B : Positive (Fin 1)) (Omega : Ordinal.{0}) (p : InfFormula)
    (fragment : OmegaFragment Omega p) (i : Index p) : OmegaFragment Omega (child B p i) := by
  cases p with
  | literal b => exact nomatch i
  | member a n positive =>
    have aBound : a ≤ Omega := by cases positive; exact fragment.le; exact fragment
    exact translation_fragment_small B.formula Omega i.val (i.property.trans_le aBound) ![n] Fin.elim0 positive
  | conjunction p q =>
    rcases i with ⟨b⟩
    cases b
    · exact fragment.2
    · exact fragment.1
  | disjunction p q =>
    rcases i with ⟨b⟩
    cases b
    · exact fragment.2
    · exact fragment.1
  | universal f => exact fragment i.down
  | existential f => exact fragment i.down

#print axioms small_parameters_fragment
#print axioms cut_rank_fragment
#print axioms translation_fragment_small
#print axioms fragment_child

end LogicLineages.PersistentMarking.Paper16ID1BoundedFragmentProofV1
