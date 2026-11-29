module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveConjunctionMonotoneProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1PositiveEvaluationTargetsV1
open Paper16ID1PositiveControlProofV1 Paper16ID1ControlledBaseProofV1

theorem encoded_conjunction_monotone {B H rho eta Gamma} (laws : SkolemLaws H)
    (arithmetic : ArithmeticHullLaws H) (height : eta ∈ H ∅) (p q r s : InfFormula)
    (pClosed : parameters p ⊆ H ∅) (qClosed : parameters q ⊆ H ∅)
    (rClosed : parameters r ⊆ H ∅) (sClosed : parameters s ⊆ H ∅)
    (left : ControlledDerivation B H rho eta (insert (dual p) (insert r Gamma)))
    (right : ControlledDerivation B H rho eta (insert (dual q) (insert s Gamma))) :
    ControlledDerivation B H rho (eta + ((6 : Nat) : Ordinal.{0}))
      (insert (dual (encodedConjunction p q)) (insert (encodedConjunction r s) Gamma)) := by
  let t := fun n : Nat => eta + (n : Ordinal.{0})
  let Uq := InfFormula.disjunction (dual q) (.literal false)
  let U := InfFormula.disjunction (dual p) Uq
  let S := InfFormula.conjunction s (.literal true)
  let V := InfFormula.conjunction r S
  let R := InfFormula.disjunction V (.literal false)
  have pNeg : parameters (dual p) ⊆ H ∅ := by rw [parameters_dual]; exact pClosed
  have qNeg : parameters (dual q) ⊆ H ∅ := by rw [parameters_dual]; exact qClosed
  have uqClosed : parameters Uq ⊆ H ∅ := Set.union_subset qNeg (Set.empty_subset _)
  have vClosed : parameters V ⊆ H ∅ := Set.union_subset rClosed (Set.union_subset sClosed (Set.empty_subset _))
  have atZeroLeft : ControlledDerivation B H rho (t 0) (insert (dual p) (insert r Gamma)) := by
    simpa only [t, Nat.cast_zero, add_zero] using left
  have atZeroRight : ControlledDerivation B H rho (t 0) (insert (dual q) (insert s Gamma)) := by
    simpa only [t, Nat.cast_zero, add_zero] using right
  have hp : ControlledDerivation B H rho (t 3) (insert r (insert U Gamma)) := by
    apply swap laws
    exact disjunction_at laws (finite_member arithmetic height 3) (finite_below eta (by decide : 0 < 3))
      (dual p) Uq true pNeg atZeroLeft
  have hqInner : ControlledDerivation B H rho (t 1) (insert Uq (insert s Gamma)) :=
    disjunction_at laws (finite_member arithmetic height 1) (finite_below eta (by decide : 0 < 1))
      (dual q) (.literal false) true qNeg atZeroRight
  have hq : ControlledDerivation B H rho (t 2) (insert s (insert U Gamma)) := by
    apply swap laws
    exact disjunction_at laws (finite_member arithmetic height 2) (finite_below eta (by decide : 1 < 2))
      (dual p) Uq false uqClosed hqInner
  have hs : ControlledDerivation B H rho (t 3) (insert S (insert U Gamma)) :=
    conjunction_at laws (finite_member arithmetic height 3) (finite_below eta (by decide : 2 < 3))
      (finite_below eta (by decide : 2 < 3)) s (.literal true) hq
      (true_at laws (finite_member arithmetic height 2))
  have hv : ControlledDerivation B H rho (t 4) (insert V (insert U Gamma)) :=
    conjunction_at laws (finite_member arithmetic height 4) (finite_below eta (by decide : 3 < 4))
      (finite_below eta (by decide : 3 < 4)) r S hp hs
  have hu : ControlledDerivation B H rho (t 5) (insert U (insert R Gamma)) := by
    apply swap laws
    exact disjunction_at laws (finite_member arithmetic height 5) (finite_below eta (by decide : 4 < 5))
      V (.literal false) true vClosed hv
  exact conjunction_at laws (finite_member arithmetic height 6) (finite_below eta (by decide : 5 < 6))
    (finite_below eta (by decide : 5 < 6)) U (.literal true) hu
    (true_at laws (finite_member arithmetic height 5))

#print axioms encoded_conjunction_monotone

end LogicLineages.PersistentMarking.Paper16ID1PositiveConjunctionMonotoneProofV1
