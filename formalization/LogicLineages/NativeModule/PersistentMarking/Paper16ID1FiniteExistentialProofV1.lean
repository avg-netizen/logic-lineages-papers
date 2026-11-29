module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteQuantifierProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteExistentialProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1
open Paper16ID1FiniteSyntaxProofV1 Paper16ID1FiniteQuantifierProofV1
open Paper16ID1FiniteLogicalProofV1 Paper16ID1FiniteBoundsProofV1 Paper16ID1InfinitaryTranslationProofV1
open Paper16ID1UniformLogicalProofV1 Paper16ID1UniformPropositionalProofV1 Paper16ID1UniformIdentityProofV1

theorem exists_translation_positive {α : Type} (phi : Formula (α ⊕ Fin 1)) (a : Ordinal.{0}) (v : α → Nat) :
    translate a v (existsOne phi) Fin.elim0 true =
      .disjunction (.existential (fun m =>
        .conjunction (translate a (Sum.elim v ![m]) phi Fin.elim0 true) (.literal true))) (.literal false) := by
  change InfFormula.disjunction (translate a v (allOne phi.not) Fin.elim0 false) (.literal false) = _
  rw [exact_AllOneTranslation]
  rfl

theorem exists_translation_negative {α : Type} (phi : Formula (α ⊕ Fin 1)) (a : Ordinal.{0}) (v : α → Nat) :
    translate a v (existsOne phi) Fin.elim0 false =
      .conjunction (.universal (fun m =>
        .disjunction (translate a (Sum.elim v ![m]) phi Fin.elim0 false) (.literal false))) (.literal true) := by
  change InfFormula.conjunction (translate a v (allOne phi.not) Fin.elim0 true) (.literal true) = _
  rw [exact_AllOneTranslation]
  rfl

theorem uniform_existential_introduction {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi : Formula (α ⊕ Fin 1)) (t : language.Term α)
    (derived : UniformDerivable B (finiteSequent B Gamma (instantiate phi t))) :
    UniformDerivable B (finiteSequent B Gamma (existsOne phi)) := by
  let f := fun (v : α → Nat) (m : Nat) => translate largeStage (Sum.elim v ![m]) phi Fin.elim0 true
  let g := fun (v : α → Nat) (m : Nat) => InfFormula.conjunction (f v m) (.literal true)
  have instanceSame (v : α → Nat) : translate largeStage v (instantiate phi t) Fin.elim0 true = f v (termValue t v) :=
    exact_InstantiateTranslation α phi t largeStage v true
  change UniformDerivable B (fun v => insert (translate largeStage v (instantiate phi t) Fin.elim0 true)
    (contextSequent B Gamma v)) at derived
  have start : UniformDerivable B (fun v => insert (f v (termValue t v)) (contextSequent B Gamma v)) := by
    simpa only [instanceSame] using derived
  have both := uniform_conjunction (contextSequent B Gamma) (fun v => f v (termValue t v))
    (fun _ => .literal true) start (uniform_true B (contextSequent B Gamma))
  have params (v : α → Nat) (m : Nat) : parameters (g v m) ⊆ baseOperator ∅ :=
    Set.union_subset (translation_parameters_base phi (Sum.elim v ![m]) Fin.elim0 true) (Set.empty_subset _)
  have inside := uniform_existential (contextSequent B Gamma) g (fun v => termValue t v)
    (fun v => params v (termValue t v)) both
  have allParams (v : α → Nat) : parameters (.existential (g v)) ⊆ baseOperator ∅ := by
    rintro a ⟨m, member⟩
    exact params v m member
  have completed := uniform_disjunction (contextSequent B Gamma) (fun v => .existential (g v))
    (fun _ => .literal false) true allParams inside
  change UniformDerivable B (fun v => insert (translate largeStage v (existsOne phi) Fin.elim0 true)
    (contextSequent B Gamma v))
  simpa only [exists_translation_positive] using completed

theorem uniform_existential_elimination {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi : Formula (α ⊕ Fin 1)) (psi : Formula α)
    (existentialProof : UniformDerivable B (finiteSequent B Gamma (existsOne phi)))
    (bodyProof : UniformDerivable B (finiteSequent B (phi :: Gamma.map weaken) (weaken psi))) :
    UniformDerivable B (finiteSequent B Gamma psi) := by
  let Delta := finiteSequent B Gamma psi
  let f := fun (v : α → Nat) (m : Nat) => translate largeStage (Sum.elim v ![m]) phi Fin.elim0 false
  have reindexed := uniform_reindex bodyProof (fun pair : (α → Nat) × Nat => Sum.elim pair.1 ![pair.2])
  have prepared : UniformDerivable B (fun pair : (α → Nat) × Nat => insert (f pair.1 pair.2) (Delta pair.1)) :=
    uniform_weaken reindexed (by
      rintro ⟨v, m⟩ p member
      dsimp [Function.comp_def, finiteSequent, contextSequent, Delta] at member ⊢
      rw [negative_context_cons, negative_context_weaken, translate_weaken] at member
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  have choices := uniform_disjunction (fun pair : (α → Nat) × Nat => Delta pair.1)
    (fun pair => f pair.1 pair.2) (fun _ => .literal false) true
    (fun pair => translation_parameters_base phi (Sum.elim pair.1 ![pair.2]) Fin.elim0 false) prepared
  have universalProof := uniform_universal Delta (fun v m => .disjunction (f v m) (.literal false)) choices
  have negativeProof := uniform_conjunction Delta (fun v => .universal (fun m => .disjunction (f v m) (.literal false)))
    (fun _ => .literal true) universalProof (uniform_true B Delta)
  apply uniform_cut Delta (fun v => translate largeStage v (existsOne phi) Fin.elim0 true)
    (Paper16ID1InfinitaryRankTargetsV1.formulaSize (existsOne phi) + 1)
    (fun v => translation_cut_bound (existsOne phi) v Fin.elim0 true)
    (fun v => translation_parameters_base (existsOne phi) v Fin.elim0 true)
  · exact uniform_weaken existentialProof (by
      intro v p member
      dsimp [Delta, finiteSequent] at member ⊢
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  · have canonical : UniformDerivable B (fun v => insert
        (translate largeStage v (existsOne phi) Fin.elim0 false) (Delta v)) := by
      simpa only [exists_translation_negative] using negativeProof
    have same (v : α → Nat) := exact_TranslationDual α 0 (existsOne phi) largeStage v Fin.elim0 true
    simp only [Bool.not_true] at same
    simpa only [same] using canonical

#print axioms exists_translation_positive
#print axioms exists_translation_negative
#print axioms uniform_existential_introduction
#print axioms uniform_existential_elimination

end LogicLineages.PersistentMarking.Paper16ID1FiniteExistentialProofV1
