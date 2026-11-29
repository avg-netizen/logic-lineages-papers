module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1KeptInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CappedMonotonicProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1CollapseContextProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1BoundedSoundnessTargetsV1 Paper16ID1SemanticCollapseTargetsV1 Paper16ID1CollapseStepTargetsV1
open Paper16ID1KeptInversionProofV1 Paper16ID1CappedMonotonicProofV1
open Paper16ID1BoundedSoundnessProofV1 Paper16ID1ControlledStructuralProofV1
open Paper16ID1ControlledReductionSetupProofV1 Paper16ID1ControlledBaseProofV1
open Paper16ID1InitialControlProofV1 Paper16PohlersOperatorProofV1

theorem closure_closed (B : Positive (Fin 1)) (g : Ordinal.{0}) : parameters (negativeClosure B Omega) ⊆ H g ∅ := by
  rw [negative_closure_parameters]
  intro a member
  have equal : a = Omega := member
  subst a
  exact (exact_SourceInitialControl g).omegaMember

theorem pair_closed (B : Positive (Fin 1)) (g : Ordinal.{0}) (n : Nat) : parameters (closurePair B n) ⊆ H g ∅ := by
  change parameters (.conjunction _ _) ⊆ H g ∅
  rw [closure_pair_parameters]
  intro a member
  have equal : a = Omega := member
  subst a
  exact (exact_SourceInitialControl g).omegaMember

theorem closed_height {B g rho alpha Gamma} (closed : ClosedSequent (H g) Gamma)
    (derived : ControlledDerivation B (H g) rho alpha Gamma) : alpha ∈ H g ∅ :=
  absorb_closed_parameters (exact_SourceOperatorSkolem Omega g) _ closed (controlled_height_member derived)

theorem source_operator_enlarge {B g h rho alpha Gamma} (below : g ≤ h)
    (derived : ControlledDerivation B (H g) rho alpha Gamma) : ControlledDerivation B (H h) rho alpha Gamma := by
  have compare := fun X => exact_SourceOperatorIndexMonotone Omega X below
  exact exact_ControlledStructural B (H g) (H h) (exact_SourceOperatorSkolem Omega h) compare
    rho rho alpha alpha Gamma Gamma derived le_rfl le_rfl Set.Subset.rfl
    (compare _ (controlled_height_member derived))

theorem swap_closure {B g rho alpha Gamma p}
    (derived : ControlledDerivation B (H g) rho alpha (insert p (insert (negativeClosure B Omega) Gamma))) :
    ControlledDerivation B (H g) rho alpha (insert (negativeClosure B Omega) (insert p Gamma)) :=
  controlled_weaken (exact_SourceOperatorSkolem Omega g) derived (by
    intro q hq
    simp only [Set.mem_insert_iff] at hq ⊢
    tauto)

theorem signed_body_parameters (B : Positive (Fin 1)) (a : Ordinal.{0}) (n : Nat) (positive : Bool) :
    parameters (Paper16ID1InfinitaryTranslationTargetsV1.translate a ![n] B.formula Fin.elim0 positive) ⊆ {a} := by
  rw [Paper16ID1TranslationShapeProofV1.exact_TranslationParameters]
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

theorem capped_choice_from_absent {B Omega theta tau Gamma p}
    (fragment : FragmentSequent Omega Gamma) (below : theta ≤ tau)
    (absent : ¬ CappedSequentTruth B Omega tau Gamma)
    (present : CappedSequentTruth B Omega theta (insert p Gamma)) :
    Paper16ID1BoundedTruthTargetsV1.cappedTruth B Omega theta p := by
  have absentSmall : ¬ CappedSequentTruth B Omega theta Gamma := by
    rintro ⟨q, member, hq⟩
    exact absent ⟨q, member, capped_monotone B Omega theta tau q (fragment q member) below hq⟩
  exact capped_child_of_absent absentSmall present

#print axioms closure_closed
#print axioms source_operator_enlarge
#print axioms capped_choice_from_absent

end LogicLineages.PersistentMarking.Paper16ID1CollapseContextProofV1
