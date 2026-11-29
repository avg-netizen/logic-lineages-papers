module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledBaseProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16PohlersOperatorTargetsV1 Paper16PohlersOperatorProofV1

theorem exact_SourceOperatorSkolem : SourceOperatorSkolem := by
  intro Omega a
  exact ⟨fun X => (exact_SeededSourceClosure Omega a
    (fun b _ => Paper16PohlersHullTargetsV1.sourceCollapse Omega b) X).2,
    exact_SourceOperatorMonotone Omega a, exact_SourceOperatorAbsorption Omega a⟩

theorem extend_skolem {H : OrdinalOperator} (laws : SkolemLaws H) (X : Set Ordinal.{0}) :
    SkolemLaws (extend H X) := by
  refine ⟨fun Y => (Set.subset_union_right).trans (laws.extensive _), ?_, ?_⟩
  · intro Y Z subset
    exact laws.monotone (Set.union_subset_union_right X subset)
  · intro Y Z subset
    exact laws.absorption (X ∪ Y) (X ∪ Z)
      (Set.union_subset ((Set.subset_union_left).trans (laws.extensive _)) subset)

theorem parameters_dual (p : InfFormula) : parameters (dual p) = parameters p := by
  induction p with
  | literal b => rfl
  | member a n positive => rfl
  | conjunction p q ihp ihq => simp only [dual, parameters, ihp, ihq]
  | disjunction p q ihp ihq => simp only [dual, parameters, ihp, ihq]
  | universal f ih => simp only [dual, parameters, ih]
  | existential f ih => simp only [dual, parameters, ih]

theorem sequent_parameters_mono : Monotone sequentParameters := by
  intro Gamma Delta included a witness
  obtain ⟨p, member, contains⟩ := witness
  exact ⟨p, included member, contains⟩

theorem sequent_parameters_insert (p : InfFormula) (Gamma : Set InfFormula) :
    sequentParameters (insert p Gamma) = parameters p ∪ sequentParameters Gamma := by
  ext a
  simp only [sequentParameters, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_union]
  constructor
  · rintro ⟨q, equal | member, contains⟩
    · exact Or.inl (equal ▸ contains)
    · exact Or.inr ⟨q, member, contains⟩
  · rintro (contains | ⟨q, member, contains⟩)
    · exact ⟨p, Or.inl rfl, contains⟩
    · exact ⟨q, Or.inr member, contains⟩

theorem controlled_height_member {B H rho alpha Gamma}
    (derived : ControlledDerivation B H rho alpha Gamma) : alpha ∈ H (sequentParameters Gamma) := by
  cases derived <;> assumption

theorem exact_ControlledErasure : ControlledErasure := by
  intro B H rho alpha Gamma derived
  induction derived with
  | conjunction p heightMember member conj heights below premises ih =>
    exact .conjunction p member conj heights below ih
  | disjunction p heightMember member disj i parameterCondition below premise ih =>
    exact .disjunction p member disj i below ih
  | cut p heightMember parameterCondition cutBound leftBelow rightBelow left right ihLeft ihRight =>
    exact .cut p cutBound leftBelow rightBelow ihLeft ihRight

#print axioms exact_SourceOperatorSkolem
#print axioms extend_skolem
#print axioms parameters_dual
#print axioms exact_ControlledErasure

end LogicLineages.PersistentMarking.Paper16ID1ControlledBaseProofV1
