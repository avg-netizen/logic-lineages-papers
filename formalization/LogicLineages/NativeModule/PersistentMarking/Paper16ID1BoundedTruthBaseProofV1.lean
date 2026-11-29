module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1TranslationShapeTargetsV1
open Paper16ID1BoundedTruthTargetsV1

theorem exact_ParameterRankBound : ParameterRankBound := by
  intro p
  induction p with
  | literal b => intro a ha; exact False.elim ha
  | member b n positive =>
    intro a ha
    have equal : a = b := ha
    subst a
    exact Ordinal.le_mul_right b Ordinal.omega0_pos
  | conjunction p q ihp ihq =>
    intro a ha
    rcases ha with left | right
    · exact (ihp a left).trans (Order.lt_succ_of_le (le_max_left (rank p) (rank q))).le
    · exact (ihq a right).trans (Order.lt_succ_of_le (le_max_right (rank p) (rank q))).le
  | disjunction p q ihp ihq =>
    intro a ha
    rcases ha with left | right
    · exact (ihp a left).trans (Order.lt_succ_of_le (le_max_left (rank p) (rank q))).le
    · exact (ihq a right).trans (Order.lt_succ_of_le (le_max_right (rank p) (rank q))).le
  | universal f ih =>
    rintro a ⟨n, ha⟩
    exact (ih n a ha).trans ((Ordinal.le_iSup (fun m => rank (f m)) n).trans (Order.lt_succ_of_le le_rfl).le)
  | existential f ih =>
    rintro a ⟨n, ha⟩
    exact (ih n a ha).trans ((Ordinal.le_iSup (fun m => rank (f m)) n).trans (Order.lt_succ_of_le le_rfl).le)

theorem exact_CappedDualTruth : CappedDualTruth := by
  intro B Omega theta p
  induction p with
  | literal b => cases b <;> simp [cappedTruth, dual]
  | member a n positive => cases positive <;> simp [cappedTruth, dual]
  | conjunction p q ihp ihq => simp only [cappedTruth, dual, ihp, ihq]; tauto
  | disjunction p q ihp ihq => simp only [cappedTruth, dual, ihp, ihq]; tauto
  | universal f ih => simp only [cappedTruth, dual, ih, not_forall]
  | existential f ih => simp only [cappedTruth, dual, ih, not_exists]

theorem exact_CappedAgreement : CappedAgreement := by
  intro B Omega theta p
  induction p with
  | literal b => intro absent; rfl
  | member a n positive =>
    intro absent
    have different : a ≠ Omega := by intro equal; subst a; exact absent (Set.mem_singleton _)
    cases positive <;> simp [cappedTruth, truth, different]
  | conjunction p q ihp ihq =>
    intro absent
    exact and_congr (ihp (fun h => absent (Or.inl h))) (ihq (fun h => absent (Or.inr h)))
  | disjunction p q ihp ihq =>
    intro absent
    exact or_congr (ihp (fun h => absent (Or.inl h))) (ihq (fun h => absent (Or.inr h)))
  | universal f ih =>
    intro absent
    exact forall_congr' (fun n => ih n (fun h => absent ⟨n, h⟩))
  | existential f ih =>
    intro absent
    exact exists_congr (fun n => ih n (fun h => absent ⟨n, h⟩))

theorem exact_PredicateFreeTranslation : PredicateFreeTranslation := by
  intro alpha n phi
  induction phi with
  | falsum => intro empty a b v xs positive; rfl
  | equal t u => intro empty a b v xs positive; rfl
  | rel R ts => intro empty; cases empty
  | imp p q ihp ihq =>
    intro empty a b v xs positive
    have hp : hasPredicate p = false := by cases h : hasPredicate p <;> simp_all [hasPredicate]
    have hq : hasPredicate q = false := by cases h : hasPredicate q <;> simp_all [hasPredicate]
    cases positive <;> simp only [translate, ihp hp a b v xs, ihq hq a b v xs]
  | all p ih =>
    intro empty a b v xs positive
    cases positive <;> simp only [translate] <;> congr 1 <;> funext m
    · exact ih empty a b v (Fin.snoc xs m) false
    · exact ih empty a b v (Fin.snoc xs m) true

#print axioms exact_ParameterRankBound
#print axioms exact_CappedDualTruth
#print axioms exact_CappedAgreement
#print axioms exact_PredicateFreeTranslation

end LogicLineages.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1
