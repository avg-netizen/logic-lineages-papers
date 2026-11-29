module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1

/-! The one-sided infinitary logical calculus, with genuine ordinal height
and cut-rank bounds. There is no rule accepting truth of a compound formula,
ID1 closure, accessibility, or the desired norm bound. The critical closure
axiom must remain an explicit sequent assumption until the collapsing proof. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryDerivationTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1

inductive InfDerivation (B : Positive (Fin 1)) (rho : Ordinal.{0}) :
    Ordinal.{0} → Set InfFormula → Prop
  | conjunction {alpha : Ordinal.{0}} {Gamma : Set InfFormula} (p : InfFormula)
      (member : p ∈ Gamma) (conj : conjunctive p = true)
      (heights : Index p → Ordinal.{0}) (below : ∀ i, heights i < alpha)
      (premises : ∀ i, InfDerivation B rho (heights i) (insert (child B p i) Gamma)) :
      InfDerivation B rho alpha Gamma
  | disjunction {alpha beta : Ordinal.{0}} {Gamma : Set InfFormula} (p : InfFormula)
      (member : p ∈ Gamma) (disj : conjunctive p = false) (i : Index p)
      (below : beta < alpha) (premise : InfDerivation B rho beta (insert (child B p i) Gamma)) :
      InfDerivation B rho alpha Gamma
  | cut {alpha beta gamma : Ordinal.{0}} {Gamma : Set InfFormula} (p : InfFormula)
      (cutBound : rank p < rho) (leftBelow : beta < alpha) (rightBelow : gamma < alpha)
      (left : InfDerivation B rho beta (insert p Gamma))
      (right : InfDerivation B rho gamma (insert (dual p) Gamma)) :
      InfDerivation B rho alpha Gamma

def SequentTruth (B : Positive (Fin 1)) (Gamma : Set InfFormula) : Prop :=
  ∃ p ∈ Gamma, truth B p

def InfinitarySoundness : Prop :=
  ∀ (B : Positive (Fin 1)) (rho alpha : Ordinal.{0}) (Gamma : Set InfFormula),
    InfDerivation B rho alpha Gamma → SequentTruth B Gamma

def InfinitaryWeakening : Prop :=
  ∀ (B : Positive (Fin 1)) (rho alpha : Ordinal.{0}) (Gamma Delta : Set InfFormula),
    InfDerivation B rho alpha Gamma → Gamma ⊆ Delta → InfDerivation B rho alpha Delta

def InfinitaryHeightMonotone : Prop :=
  ∀ (B : Positive (Fin 1)) (rho alpha beta : Ordinal.{0}) (Gamma : Set InfFormula),
    InfDerivation B rho alpha Gamma → alpha ≤ beta → InfDerivation B rho beta Gamma

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryDerivationTargetsV1
