module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryRankProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowExternalIDStageProof

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryFormulaProofV1 Paper16ID1InfinitaryTranslationProofV1
open Paper16ID1InfinitaryRankProofV1
open NumberedWindowExternalIDStages ExternalOrdinalInterfaceID1Targets

theorem stage_iff_body (B : Positive (Fin 1)) (a : Ordinal.{0}) (n : Nat) :
    stage (· < ·) Ordinal.lt_wf (bodyOperator B) a n ↔
      truth B (translate a ![n] B.formula Fin.elim0 true) := by
  rw [exact_TranslationTruth]
  simp only [signedTruth, if_true]
  change stage (· < ·) Ordinal.lt_wf (bodyOperator B) a n ↔ bodyOperator B (belowStage B a) n
  rw [NumberedWindowExternalIDStageProof.stageEq]
  have same : (fun m => ∃ b : Ordinal.{0}, ∃ _ : b < a,
      stage (· < ·) Ordinal.lt_wf (bodyOperator B) b m) = belowStage B a := by
    funext m
    apply propext
    change (∃ b : Ordinal.{0}, ∃ _ : b < a, stage (· < ·) Ordinal.lt_wf (bodyOperator B) b m) ↔
      ∃ b : Ordinal.{0}, b < a ∧ stage (· < ·) Ordinal.lt_wf (bodyOperator B) b m
    simp only [exists_prop]
  rw [same]

theorem signed_body_iff (B : Positive (Fin 1)) (a : Ordinal.{0}) (n : Nat) (positive : Bool) :
    truth B (translate a ![n] B.formula Fin.elim0 positive) ↔
      signedTruth positive (stage (· < ·) Ordinal.lt_wf (bodyOperator B) a n) := by
  cases positive
  · rw [show false = !true from rfl, exact_TranslationDual, exact_DualTruth]
    exact not_congr (stage_iff_body B a n).symm
  · exact (stage_iff_body B a n).symm

theorem exact_TruthDecomposition : TruthDecomposition := by
  classical
  intro B p
  cases p with
  | literal value => cases value <;> simp [truth, conjunctive, Index]
  | member a n positive =>
    cases positive
    · simp only [truth, conjunctive, Bool.not_false, if_true, Bool.false_eq_true, if_false, child]
      constructor
      · intro absent b
        exact (signed_body_iff B b.val n false).mpr (fun hb => absent ⟨b.val, b.property, hb⟩)
      · intro every witness
        obtain ⟨b, below, hb⟩ := witness
        exact (signed_body_iff B b n false).mp (every ⟨b, below⟩) hb
    · simp only [truth, conjunctive, Bool.not_true, if_false, if_true, child]
      constructor
      · rintro ⟨b, below, hb⟩
        exact ⟨⟨b, below⟩, (signed_body_iff B b n true).mpr hb⟩
      · rintro ⟨b, hb⟩
        exact ⟨b.val, b.property, (signed_body_iff B b.val n true).mp hb⟩
  | conjunction p q =>
    simp only [truth, conjunctive, if_true, Index, child]
    constructor
    · intro both i; cases i with | up b => cases b <;> simp [both]
    · intro both; exact ⟨both ⟨true⟩, both ⟨false⟩⟩
  | disjunction p q =>
    simp only [truth, conjunctive, if_false, Index, child]
    constructor
    · rintro (left | right)
      · exact ⟨⟨true⟩, left⟩
      · exact ⟨⟨false⟩, right⟩
    · rintro ⟨⟨b⟩, hb⟩; cases b
      · exact Or.inr hb
      · exact Or.inl hb
  | universal f => simp only [truth, conjunctive, if_true, Index, child, ULift.forall]
  | existential f => simp [truth, conjunctive, Index, child]

theorem exact_StrictChildRank : StrictChildRank := by
  intro B p i
  cases p with
  | literal value => exact nomatch i
  | member a n positive =>
    exact exact_LowerStageTranslationRank (Fin 1) 0 B.formula a i.val ![n] Fin.elim0 positive i.property
  | conjunction p q =>
    rcases i with ⟨b⟩
    cases b
    · exact Order.lt_succ_of_le (le_max_right (rank p) (rank q))
    · exact Order.lt_succ_of_le (le_max_left (rank p) (rank q))
  | disjunction p q =>
    rcases i with ⟨b⟩
    cases b
    · exact Order.lt_succ_of_le (le_max_right (rank p) (rank q))
    · exact Order.lt_succ_of_le (le_max_left (rank p) (rank q))
  | universal f => exact Order.lt_succ_of_le (Ordinal.le_iSup (fun n => rank (f n)) i.down)
  | existential f => exact Order.lt_succ_of_le (Ordinal.le_iSup (fun n => rank (f n)) i.down)

#print axioms exact_TruthDecomposition
#print axioms exact_StrictChildRank

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1
