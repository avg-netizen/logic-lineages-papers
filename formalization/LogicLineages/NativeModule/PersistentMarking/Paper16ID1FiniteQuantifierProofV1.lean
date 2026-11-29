module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteQuantifierProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1
open Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1FiniteLogicalProofV1 Paper16ID1FiniteSyntaxProofV1
open Paper16ID1UniformLogicalProofV1 Paper16ID1UniformPropositionalProofV1 Paper16ID1UniformIdentityProofV1

theorem negative_context_weaken {α : Type} (Gamma : List (Formula α)) (v : α → Nat) (m : Nat) :
    negativeContext (Gamma.map weaken) (Sum.elim v ![m]) = negativeContext Gamma v := by
  ext p
  constructor
  · rintro ⟨psi, member, equal⟩
    obtain ⟨phi, sourceMember, sameFormula⟩ := List.mem_map.mp member
    subst psi
    exact ⟨phi, sourceMember, (translate_weaken phi largeStage v m false).symm.trans equal⟩
  · rintro ⟨phi, member, equal⟩
    exact ⟨weaken phi, List.mem_map.mpr ⟨phi, member, rfl⟩,
      (translate_weaken phi largeStage v m false).trans equal⟩

theorem context_sequent_weaken {α : Type} (B : Positive (Fin 1))
    (Gamma : List (Formula α)) (v : α → Nat) (m : Nat) :
    contextSequent B (Gamma.map weaken) (Sum.elim v ![m]) = contextSequent B Gamma v := by
  unfold contextSequent
  rw [negative_context_weaken]

theorem uniform_universal_introduction {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi : Formula (α ⊕ Fin 1))
    (derived : UniformDerivable B (finiteSequent B (Gamma.map weaken) phi)) :
    UniformDerivable B (finiteSequent B Gamma (allOne phi)) := by
  let f := fun (v : α → Nat) (m : Nat) => translate largeStage (Sum.elim v ![m]) phi Fin.elim0 true
  have reindexed := uniform_reindex derived (fun pair : (α → Nat) × Nat => Sum.elim pair.1 ![pair.2])
  have prepared : UniformDerivable B (fun pair : (α → Nat) × Nat =>
      insert (f pair.1 pair.2) (contextSequent B Gamma pair.1)) := by
    simpa only [Function.comp_def, finiteSequent, context_sequent_weaken] using reindexed
  have completed := uniform_universal (contextSequent B Gamma) f prepared
  have same (v : α → Nat) : translate largeStage v (allOne phi) Fin.elim0 true = .universal (f v) :=
    exact_AllOneTranslation α phi largeStage v true
  change UniformDerivable B (fun v => insert (translate largeStage v (allOne phi) Fin.elim0 true) (contextSequent B Gamma v))
  simpa only [same] using completed

theorem uniform_universal_elimination {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi : Formula (α ⊕ Fin 1)) (t : language.Term α)
    (derived : UniformDerivable B (finiteSequent B Gamma (allOne phi))) :
    UniformDerivable B (finiteSequent B Gamma (instantiate phi t)) := by
  let f := fun (v : α → Nat) (m : Nat) => translate largeStage (Sum.elim v ![m]) phi Fin.elim0 true
  have same (v : α → Nat) : translate largeStage v (allOne phi) Fin.elim0 true = .universal (f v) :=
    exact_AllOneTranslation α phi largeStage v true
  have prepared : UniformDerivable B (fun v => insert (.universal (f v)) (contextSequent B Gamma v)) := by
    change UniformDerivable B (fun v => insert (translate largeStage v (allOne phi) Fin.elim0 true) (contextSequent B Gamma v)) at derived
    simpa only [same] using derived
  have params (v : α → Nat) : parameters (.universal (f v)) ⊆ baseOperator ∅ := by
    rw [← same v]
    exact translation_parameters_base (allOne phi) v Fin.elim0 true
  have inverted := uniform_conjunctive_inversion (contextSequent B Gamma) (fun v => .universal (f v))
    (fun _ => rfl) (fun v => ⟨termValue t v⟩) params prepared
  have instanceSame (v : α → Nat) : translate largeStage v (instantiate phi t) Fin.elim0 true = f v (termValue t v) :=
    exact_InstantiateTranslation α phi t largeStage v true
  change UniformDerivable B (fun v => insert (translate largeStage v (instantiate phi t) Fin.elim0 true) (contextSequent B Gamma v))
  simpa only [instanceSame, Paper16ID1InfinitaryDecompositionTargetsV1.child] using inverted

#print axioms uniform_universal_introduction
#print axioms uniform_universal_elimination

end LogicLineages.PersistentMarking.Paper16ID1FiniteQuantifierProofV1
