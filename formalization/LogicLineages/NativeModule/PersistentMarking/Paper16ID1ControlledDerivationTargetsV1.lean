module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorTargetsV1

/-! Operator control following Pohlers9.3.7–9.3.8. A stage atom contributes
only its displayed bound to parameters; the smaller unfolding indices remain
bound. Heights belong to H(par Gamma); disjunction and cut premises also
obey the finite-inference parameter condition. The infinitely branching
conjunction rule keeps the same operator, with child parameters explicit. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1

abbrev OrdinalOperator := Set Ordinal.{0} → Set Ordinal.{0}

structure SkolemLaws (H : OrdinalOperator) : Prop where
  extensive : ∀ X, X ⊆ H X
  monotone : Monotone H
  absorption : ∀ X Y, Y ⊆ H X → H Y ⊆ H X

def extend (H : OrdinalOperator) (X : Set Ordinal.{0}) : OrdinalOperator := fun Y => H (X ∪ Y)

def parameters : InfFormula → Set Ordinal.{0}
  | .literal _ => ∅
  | .member a _ _ => {a}
  | .conjunction p q => parameters p ∪ parameters q
  | .disjunction p q => parameters p ∪ parameters q
  | .universal f => {a | ∃ n, a ∈ parameters (f n)}
  | .existential f => {a | ∃ n, a ∈ parameters (f n)}

def sequentParameters (Gamma : Set InfFormula) : Set Ordinal.{0} :=
  {a | ∃ p ∈ Gamma, a ∈ parameters p}

inductive ControlledDerivation (B : Positive (Fin 1)) (H : OrdinalOperator) (rho : Ordinal.{0}) :
    Ordinal.{0} → Set InfFormula → Prop
  | conjunction {alpha : Ordinal.{0}} {Gamma : Set InfFormula} (p : InfFormula)
      (heightMember : alpha ∈ H (sequentParameters Gamma))
      (member : p ∈ Gamma) (conj : conjunctive p = true)
      (heights : Index p → Ordinal.{0}) (below : ∀ i, heights i < alpha)
      (premises : ∀ i, ControlledDerivation B H rho (heights i) (insert (child B p i) Gamma)) :
      ControlledDerivation B H rho alpha Gamma
  | disjunction {alpha beta : Ordinal.{0}} {Gamma : Set InfFormula} (p : InfFormula)
      (heightMember : alpha ∈ H (sequentParameters Gamma))
      (member : p ∈ Gamma) (disj : conjunctive p = false) (i : Index p)
      (parameterCondition : parameters (child B p i) ⊆ H (sequentParameters Gamma))
      (below : beta < alpha)
      (premise : ControlledDerivation B H rho beta (insert (child B p i) Gamma)) :
      ControlledDerivation B H rho alpha Gamma
  | cut {alpha beta gamma : Ordinal.{0}} {Gamma : Set InfFormula} (p : InfFormula)
      (heightMember : alpha ∈ H (sequentParameters Gamma))
      (parameterCondition : parameters p ⊆ H (sequentParameters Gamma))
      (cutBound : rank p < rho) (leftBelow : beta < alpha) (rightBelow : gamma < alpha)
      (left : ControlledDerivation B H rho beta (insert p Gamma))
      (right : ControlledDerivation B H rho gamma (insert (dual p) Gamma)) :
      ControlledDerivation B H rho alpha Gamma

def SourceOperatorSkolem : Prop := ∀ Omega a : Ordinal.{0},
  SkolemLaws (Paper16PohlersOperatorTargetsV1.sourceOperator Omega a)

def ControlledErasure : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator) (rho alpha : Ordinal.{0}) (Gamma : Set InfFormula),
    ControlledDerivation B H rho alpha Gamma → InfDerivation B rho alpha Gamma

def ControlledStructural : Prop :=
  ∀ (B : Positive (Fin 1)) (H K : OrdinalOperator), SkolemLaws K →
    (∀ X, H X ⊆ K X) → ∀ (rho sigma alpha beta : Ordinal.{0}) (Gamma Delta : Set InfFormula),
      ControlledDerivation B H rho alpha Gamma → rho ≤ sigma → alpha ≤ beta → Gamma ⊆ Delta →
      beta ∈ K (sequentParameters Delta) → ControlledDerivation B K sigma beta Delta

end LogicLineages.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1
