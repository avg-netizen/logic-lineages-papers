module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteAtomAdapterTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperatorsSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteAtomAdapterProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticOperatorsSupportProof SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1 Paper16ID1SemanticCollapseTargetsV1
open Paper16ID1FiniteAtomAdapterTargetsV1 Paper16ID1PositiveRelabelProofV1
open Paper16ID1ControlledReductionSetupProofV1 Paper16ID1FiniteBoundsProofV1

theorem atom_translation {α : Type} (n : Nat) (v : α → Nat) :
    translate largeStage v (Positive.predicate (α := α) (numeral n)).formula Fin.elim0 true = .member largeStage n true := by
  have value : termValue (arithmeticEmbedding.onTerm (numeral n)) v = n := by
    letI := naturalStructure (fun _ => False)
    letI := expansion (fun _ => False)
    unfold termValue
    rw [arithmeticEmbedding.realize_onTerm]
    exact numeralTruth n v
  rw [translate_predicate, value]

theorem exact_AtomEmbeddingFromUniform : AtomEmbeddingFromUniform := by
  intro embedding B n finiteProof
  let phi := (Positive.predicate (α := Empty) (numeral n)).formula
  obtain ⟨k, beta, below, member, proofs⟩ := embedding B Empty [] phi finiteProof
  let v : Empty → Nat := fun x => nomatch x
  refine ⟨k, beta, below, ?_⟩
  apply controlled_weaken base_skolem (proofs v)
  intro p present
  rcases present with same | same | ⟨psi, impossible, equal⟩
  · have atom : translate largeStage v phi Fin.elim0 true = .member largeStage n true := atom_translation n v
    exact Or.inr (same.trans atom)
  · exact Or.inl same
  · cases impossible

#print axioms atom_translation
#print axioms exact_AtomEmbeddingFromUniform

end LogicLineages.PersistentMarking.Paper16ID1FiniteAtomAdapterProofV1
