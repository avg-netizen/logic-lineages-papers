module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledIdentityStepProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDualTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1ControlledBaseProofV1
open Paper16ID1ControlledReductionSetupProofV1 Paper16ID1InfinitaryDualProofV1
open Paper16ID1TautologyHeightProofV1

theorem controlled_identity_step (B : Positive (Fin 1)) (H : OrdinalOperator)
    (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H) (p : InfFormula)
    (Gamma : Set InfFormula) (alpha : Ordinal.{0}) (conj : conjunctive p = true)
    (member : p ∈ Gamma) (dualMember : dual p ∈ Gamma)
    (heightMember : alpha ∈ H (sequentParameters Gamma))
    (heights : Index p → Ordinal.{0}) (below : ∀ i, heights i + 1 < alpha)
    (identities : ∀ i, ControlledDerivation B H 0 (heights i)
      (insert (dual (child B p i)) (insert (child B p i) Gamma))) :
    ControlledDerivation B H 0 alpha Gamma := by
  refine .conjunction p heightMember member conj (fun i => heights i + 1) below ?_
  intro i
  have params : parameters (dual (child B p i)) ⊆ H (sequentParameters (insert (child B p i) Gamma)) := by
    rw [parameters_dual]
    intro a ha
    exact laws.extensive _ ⟨child B p i, Set.mem_insert _ _, ha⟩
  have childHeight := drop_controlled_formula laws (dual (child B p i)) _ _ params Set.Subset.rfl
    (controlled_height_member (identities i))
  have successorHeight := arithmetic.add _ (heights i) childHeight 1 (by simpa only [Nat.cast_one] using natural_member arithmetic _ 1)
  have disj : conjunctive (dual p) = false := by rw [exact_DualConjunctive, conj]; rfl
  refine .disjunction (dual p) successorHeight (Set.mem_insert_of_mem _ dualMember) disj
    ((dualIndex p).symm i) ?_ (Order.lt_succ_of_le le_rfl) ?_
  · simpa only [exact_DualChild] using params
  · simpa only [exact_DualChild] using identities i

#print axioms controlled_identity_step

end LogicLineages.PersistentMarking.Paper16ID1ControlledIdentityStepProofV1
