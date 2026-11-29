module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1

open Paper16ID1InfinitaryFormulaTargetsV1

theorem exact_DualInvolution : DualInvolution := by
  intro p
  induction p with
  | literal b => cases b <;> rfl
  | member a n p => cases p <;> rfl
  | conjunction p q ihp ihq => simp only [dual, ihp, ihq]
  | disjunction p q ihp ihq => simp only [dual, ihp, ihq]
  | universal f ih => simp only [dual]; congr 1; funext n; exact ih n
  | existential f ih => simp only [dual]; congr 1; funext n; exact ih n

theorem exact_DualTruth : DualTruth := by
  intro B p
  induction p with
  | literal b => cases b <;> simp [dual, truth]
  | member a n p => cases p <;> simp [dual, truth]
  | conjunction p q ihp ihq => simp only [dual, truth, ihp, ihq]; tauto
  | disjunction p q ihp ihq => simp only [dual, truth, ihp, ihq]; tauto
  | universal f ih => simp only [dual, truth, ih, not_forall]
  | existential f ih => simp only [dual, truth, ih, not_exists]

theorem exact_DualRank : DualRank := by
  intro p
  induction p with
  | literal b => rfl
  | member a n p => rfl
  | conjunction p q ihp ihq => simp only [dual, rank, ihp, ihq]
  | disjunction p q ihp ihq => simp only [dual, rank, ihp, ihq]
  | universal f ih => simp only [dual, rank, ih]
  | existential f ih => simp only [dual, rank, ih]

#print axioms exact_DualInvolution
#print axioms exact_DualTruth
#print axioms exact_DualRank

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1
