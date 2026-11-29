module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveParametersProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveEnlargeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveConjunctionMonotoneProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveOtherConnectivesProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveMonotonicityProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1PositiveMonotonicityTargetsV1
open Paper16ID1PositiveParametersProofV1 Paper16ID1PositiveControlProofV1 Paper16ID1PositiveEnlargeProofV1
open Paper16ID1PositiveConjunctionMonotoneProofV1 Paper16ID1PositiveOtherConnectivesProofV1

theorem exact_ControlledPositiveMonotonicity : ControlledPositiveMonotonicity := by
  intro B H laws arithmetic rho eta Gamma P Q etaMember pClosed qClosed atoms alpha C
  induction C with
  | arithmetic phi => intro v; exact arithmetic_identity B H laws arithmetic rho eta etaMember phi v true Gamma
  | predicate t =>
    intro v
    simpa only [positiveValue, positiveHeight, Nat.cast_zero, add_zero] using atoms (termValue (arithmeticEmbedding.onTerm t) v)
  | conj p q ihp ihq =>
    intro v
    let ceiling := eta + ((max (positiveHeight p) (positiveHeight q) : Nat) : Ordinal.{0})
    have ceilingMember : ceiling ∈ H ∅ := finite_member arithmetic etaMember _
    have leftBelow : eta + (positiveHeight p : Ordinal.{0}) ≤ ceiling := by
      apply (add_le_add_iff_left eta).mpr
      exact_mod_cast Nat.le_max_left (positiveHeight p) (positiveHeight q)
    have rightBelow : eta + (positiveHeight q : Ordinal.{0}) ≤ ceiling := by
      apply (add_le_add_iff_left eta).mpr
      exact_mod_cast Nat.le_max_right (positiveHeight p) (positiveHeight q)
    have compared := encoded_conjunction_monotone laws arithmetic ceilingMember
      (positiveValue P v p) (positiveValue P v q) (positiveValue Q v p) (positiveValue Q v q)
      (positive_parameters P pClosed p v) (positive_parameters P pClosed q v)
      (positive_parameters Q qClosed p v) (positive_parameters Q qClosed q v)
      (enlarge_height laws ceilingMember leftBelow (ihp v)) (enlarge_height laws ceilingMember rightBelow (ihq v))
    simpa only [positiveValue, positiveHeight, ceiling, Nat.cast_add, add_assoc] using compared
  | guarded guard p ih =>
    intro v
    let arithSize := 2 * Paper16ID1InfinitaryRankTargetsV1.formulaSize (arithmeticEmbedding.onFormula guard)
    let ceiling := eta + ((max arithSize (positiveHeight p) : Nat) : Ordinal.{0})
    have ceilingMember : ceiling ∈ H ∅ := finite_member arithmetic etaMember _
    have arithmeticBelow : eta + (arithSize : Ordinal.{0}) ≤ ceiling := by
      apply (add_le_add_iff_left eta).mpr
      exact_mod_cast Nat.le_max_left arithSize (positiveHeight p)
    have childBelow : eta + (positiveHeight p : Ordinal.{0}) ≤ ceiling := by
      apply (add_le_add_iff_left eta).mpr
      exact_mod_cast Nat.le_max_right arithSize (positiveHeight p)
    have identity := arithmetic_identity B H laws arithmetic rho eta etaMember guard v false Gamma
    have compared := guarded_monotone laws arithmetic ceilingMember
      (translate 0 v (arithmeticEmbedding.onFormula guard) Fin.elim0 false) (positiveValue P v p) (positiveValue Q v p)
      (by rw [arithmetic_parameters]; exact Set.empty_subset _)
      (positive_parameters Q qClosed p v)
      (enlarge_height laws ceilingMember arithmeticBelow identity) (enlarge_height laws ceilingMember childBelow (ih v))
    simpa only [positiveValue, positiveHeight, ceiling, arithSize, Nat.cast_add, add_assoc] using compared
  | all p ih =>
    intro v
    have compared := universal_monotone laws arithmetic (finite_member arithmetic etaMember (positiveHeight p))
      (fun n => positiveValue P (Sum.elim v ![n]) p) (fun n => positiveValue Q (Sum.elim v ![n]) p)
      (fun n => positive_parameters P pClosed p (Sum.elim v ![n])) (fun n => ih (Sum.elim v ![n]))
    simpa only [positiveValue, positiveHeight, Nat.cast_add, add_assoc] using compared

#print axioms exact_ControlledPositiveMonotonicity

end LogicLineages.PersistentMarking.Paper16ID1PositiveMonotonicityProofV1
