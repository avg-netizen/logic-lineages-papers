module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveFragmentTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveFragmentProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1PositiveFragmentTargetsV1

theorem polarity_cast {α : Type} {n : Nat} (phi : language.BoundedFormula α n) :
    ∀ (m : Nat) (h : n ≤ m) (positive : Bool), polarity positive (phi.castLE h) ↔ polarity positive phi := by
  induction phi with
  | falsum => intro m h positive; rfl
  | equal t u => intro m h positive; rfl
  | rel R ts => intro m h positive; rfl
  | imp p q ihp ihq => intro m h positive; exact and_congr (ihp m h (!positive)) (ihq m h positive)
  | all p ih => intro m h positive; exact ih (m + 1) _ positive

theorem polarity_map {α β : Type} {g : Nat → Nat}
    (ft : ∀ n, language.Term (α ⊕ Fin n) → language.Term (β ⊕ Fin (g n)))
    (h : ∀ n, language.BoundedFormula β (g (n + 1)) → language.BoundedFormula β (g n + 1))
    (preserves : ∀ n psi positive, polarity positive (h n psi) ↔ polarity positive psi)
    {n : Nat} (phi : language.BoundedFormula α n) :
    ∀ positive, polarity positive (phi.mapTermRel ft (fun _ => id) h) ↔ polarity positive phi := by
  induction phi with
  | falsum => intro positive; rfl
  | equal t u => intro positive; rfl
  | rel R ts => intro positive; rfl
  | imp p q ihp ihq => intro positive; exact and_congr (ihp (!positive)) (ihq positive)
  | all p ih => intro positive; exact (preserves _ _ positive).trans (ih positive)

theorem polarity_relabel {α β : Type} {m n : Nat} (f : α → β ⊕ Fin m)
    (phi : language.BoundedFormula α n) (positive : Bool) : polarity positive (phi.relabel f) ↔ polarity positive phi := by
  unfold BoundedFormula.relabel
  apply polarity_map
  intro k psi sign
  exact polarity_cast psi _ _ sign

theorem polarity_alls {α : Type} {n : Nat} (phi : language.BoundedFormula α n) (positive : Bool) :
    polarity positive phi.alls ↔ polarity positive phi := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih phi.all

theorem arithmetic_polarity {α : Type} {n : Nat}
    (phi : LogicLineages.OrdinalComparison.TerminationOrdering.OrdinaryArithmetic.arithmeticLanguage.BoundedFormula α n) :
    ∀ positive, polarity positive (arithmeticEmbedding.onBoundedFormula phi) := by
  induction phi with
  | falsum => intro positive; trivial
  | equal t u => intro positive; trivial
  | rel R ts => exact nomatch R
  | imp p q ihp ihq => intro positive; exact ⟨ihp (!positive), ihq positive⟩
  | all p ih => exact ih

theorem exact_PositiveBodyPolarity : PositiveBodyPolarity := by
  intro alpha B
  induction B with
  | arithmetic phi => exact arithmetic_polarity phi true
  | predicate t => rfl
  | conj p q ihp ihq =>
    change (polarity true p.formula ∧ (polarity true q.formula ∧ True)) ∧ True
    exact ⟨⟨ihp, ihq, True.intro⟩, True.intro⟩
  | guarded g p ih => exact ⟨arithmetic_polarity g false, ih⟩
  | all p ih => exact (polarity_alls _ true).mpr ((polarity_relabel id p.formula true).mpr ih)

theorem exact_PolarityFragment : PolarityFragment := by
  intro alpha n phi
  induction phi with
  | falsum => intro Omega a v xs positive hyp bound; cases positive <;> trivial
  | equal t u => intro Omega a v xs positive hyp bound; trivial
  | rel R ts =>
    intro Omega a v xs positive hyp bound
    cases R
    have same : positive = true := hyp
    subst positive
    exact bound
  | imp p q ihp ihq =>
    intro Omega a v xs positive hyp bound
    cases positive
    · exact ⟨ihp Omega a v xs true hyp.1 bound, ihq Omega a v xs false hyp.2 bound⟩
    · exact ⟨ihp Omega a v xs false hyp.1 bound, ihq Omega a v xs true hyp.2 bound⟩
  | all p ih =>
    intro Omega a v xs positive hyp bound
    cases positive <;> exact fun n => ih Omega a v (Fin.snoc xs n) _ hyp bound

theorem exact_PositiveBodyFragment : PositiveBodyFragment := by
  intro alpha B Omega a v bound
  exact exact_PolarityFragment alpha 0 B.formula Omega a v Fin.elim0 true (exact_PositiveBodyPolarity alpha B) bound

#print axioms exact_PositiveBodyPolarity
#print axioms exact_PolarityFragment
#print axioms exact_PositiveBodyFragment

end LogicLineages.PersistentMarking.Paper16ID1PositiveFragmentProofV1
