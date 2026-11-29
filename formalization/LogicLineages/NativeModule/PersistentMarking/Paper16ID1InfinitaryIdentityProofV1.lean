module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryIdentityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryIdentityProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1 Paper16ID1InfinitaryDualTargetsV1
open Paper16ID1InfinitaryIdentityTargetsV1
open Paper16ID1InfinitaryDerivationProofV1 Paper16ID1InfinitaryDualProofV1
open Paper16ID1InfinitaryDecompositionProofV1 Paper16ID1InfinitaryFormulaProofV1

theorem two_rank_step {a b : Ordinal.{0}} (below : a < b) : 2 * a + 1 < 2 * b := by
  calc
    2 * a + 1 < 2 * a + 2 := (add_lt_add_iff_left _).mpr (by exact_mod_cast (show (1 : Nat) < 2 by decide))
    _ = 2 * (a + 1) := by rw [mul_add, mul_one]
    _ ≤ 2 * b := mul_le_mul_right (Order.succ_le_iff.mpr below) _

theorem conjunctive_identity (B : Positive (Fin 1)) (p : InfFormula)
    (conj : conjunctive p = true)
    (childIdentities : ∀ i, InfDerivation B 0 (2 * rank (child B p i))
      {child B p i, dual (child B p i)}) : InfDerivation B 0 (2 * rank p) {p, dual p} := by
  classical
  refine .conjunction p (by simp) conj
    (fun i => 2 * rank (child B p i) + 1)
    (fun i => two_rank_step (exact_StrictChildRank B p i)) ?_
  intro i
  have disj : conjunctive (dual p) = false := by rw [exact_DualConjunctive, conj]; rfl
  refine .disjunction (dual p) (by simp) disj ((dualIndex p).symm i) (Order.lt_succ_of_le le_rfl) ?_
  rw [exact_DualChild]
  refine exact_InfinitaryWeakening B 0 _ _ _ (childIdentities i) ?_
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
  tauto

theorem exact_BoundedIdentity : BoundedIdentity := by
  intro B p
  have general : ∀ a : Ordinal.{0}, ∀ q : InfFormula, rank q = a →
      InfDerivation B 0 (2 * rank q) {q, dual q} := fun a =>
    Ordinal.lt_wf.induction (C := fun a => ∀ q : InfFormula, rank q = a →
      InfDerivation B 0 (2 * rank q) {q, dual q}) a (fun a ih => by
      intro q same
      cases conj : conjunctive q with
      | false =>
        have dualConj : conjunctive (dual q) = true := by rw [exact_DualConjunctive, conj]; rfl
        have identity := conjunctive_identity B (dual q) dualConj (fun i =>
          ih (rank (child B (dual q) i)) (by
            rw [← same, ← exact_DualRank q]
            exact exact_StrictChildRank B (dual q) i)
            (child B (dual q) i) rfl)
        simpa only [exact_DualRank q, exact_DualInvolution q, Set.pair_comm] using identity
      | true =>
        exact conjunctive_identity B q conj (fun i =>
          ih (rank (child B q i)) (by rw [← same]; exact exact_StrictChildRank B q i)
            (child B q i) rfl))
  exact general (rank p) p rfl

#print axioms exact_BoundedIdentity

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryIdentityProofV1
