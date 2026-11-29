module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedLogicalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedFragmentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedLogicalProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1InitialControlTargetsV1
open Paper16ID1BoundedLogicalTargetsV1 Paper16ID1BoundedTruthBaseProofV1
open Paper16ID1BoundedFragmentProofV1 Paper16ID1TranslationShapeTargetsV1
open Paper16ID1TranslationShapeProofV1 Paper16ID1InitialControlProofV1
open Paper16ID1InfinitaryDecompositionProofV1
open NumberedWindowExternalIDStages ExternalOrdinalInterfaceID1Targets

theorem capped_body_iff (B : Positive (Fin 1)) (Omega theta b : Ordinal.{0}) (n : Nat)
    (positive : Bool) (below : b < Omega) :
    cappedTruth B Omega theta (translate b ![n] B.formula Fin.elim0 positive) ↔
      signedTruth positive (stage (· < ·) Ordinal.lt_wf (bodyOperator B) b n) := by
  have absent : Omega ∉ parameters (translate b ![n] B.formula Fin.elim0 positive) := by
    intro contains
    exact (lt_irrefl Omega) (translation_parameters_small B.formula Omega b below ![n] Fin.elim0 positive Omega contains)
  exact (exact_CappedAgreement B Omega theta _ absent).trans (signed_body_iff B b n positive)

theorem exact_CappedConjunction : CappedConjunction := by
  intro B Omega theta p fragment conj children
  cases p with
  | literal b =>
    cases b
    · cases conj
    · rfl
  | member a n positive =>
    cases positive
    · have smaller : a < Omega := fragment
      have absent : a ≠ Omega := ne_of_lt smaller
      change ¬ belowStage B (if a = Omega then theta else a) n
      rw [if_neg absent]
      rintro ⟨b, below, staged⟩
      exact (capped_body_iff B Omega theta b n false (below.trans smaller)).mp (children ⟨b, below⟩) staged
    · cases conj
  | conjunction p q => exact ⟨children ⟨true⟩, children ⟨false⟩⟩
  | disjunction p q => cases conj
  | universal f => exact fun n => children ⟨n⟩
  | existential f => cases conj

theorem exact_CappedDisjunction : CappedDisjunction := by
  intro B H Omega theta control p fragment disj i params chosen
  cases p with
  | literal b => exact nomatch i
  | member a n positive =>
    cases positive
    · cases disj
    · have smaller : i.val < Omega := i.property.trans_le fragment
      change cappedTruth B Omega theta (translate i.val ![n] B.formula Fin.elim0 true) at chosen
      by_cases equal : a = Omega
      · subst a
        change belowStage B (if Omega = Omega then theta else Omega) n
        rw [if_pos rfl]
        cases pred : hasPredicate B.formula
        · rw [exact_PredicateFreeTranslation (Fin 1) 0 B.formula pred i.val 0 ![n] Fin.elim0 true] at chosen
          exact ⟨0, theta_positive control, (capped_body_iff B Omega theta 0 n true control.omegaPositive).mp chosen⟩
        · have member : i.val ∈ H ∅ := params (by
            change i.val ∈ parameters (translate i.val ![n] B.formula Fin.elim0 true)
            rw [exact_TranslationParameters, pred]; exact Set.mem_singleton _)
          exact ⟨i.val, (control.initial i.val smaller).mp member,
            (capped_body_iff B Omega theta i.val n true smaller).mp chosen⟩
      · change belowStage B (if a = Omega then theta else a) n
        rw [if_neg equal]
        exact ⟨i.val, i.property, (capped_body_iff B Omega theta i.val n true smaller).mp chosen⟩
  | conjunction p q => cases disj
  | disjunction p q =>
    rcases i with ⟨b⟩
    cases b
    · exact Or.inr chosen
    · exact Or.inl chosen
  | universal f => cases disj
  | existential f => exact ⟨i.down, chosen⟩

#print axioms capped_body_iff
#print axioms exact_CappedConjunction
#print axioms exact_CappedDisjunction

end LogicLineages.PersistentMarking.Paper16ID1BoundedLogicalProofV1
