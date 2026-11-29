module

public import LogicLineages.NativeModule.PersistentMarking.ActualCollapseDefinitions
public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.SetTheory.Ordinal.Veblen

/-! Addition preserves the actual coefficient-norm threshold at a countable
strongly critical ordinal. The CNF statement tracks both exponents and merged
coefficients, not only exponent membership. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormAdditionTargetsV1

def CnfBound (B t : Ordinal.{0}) (K : Set Ordinal.{0}) (a : Ordinal.{0}) : Prop :=
  ∀ p ∈ Ordinal.CNF B a, p.1 ∈ K ∧ p.2 < t

def CnfBoundAddition : Prop :=
  ∀ B t : Ordinal.{0}, 1 < B → Ordinal.IsPrincipal (· + ·) B →
    Ordinal.IsPrincipal (· + ·) t → t ≤ B →
    ∀ (K : Set Ordinal.{0}) (a b : Ordinal.{0}),
      CnfBound B t K a → CnfBound B t K b → CnfBound B t K (a + b)

def CoefficientNormAddition : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma → t < Ordinal.omega 1 →
    ∀ a b : Ordinal.{0}, a + b < ActualOmegaTower.endpoint →
      ActualCollapse.coefficientNorm a < t → ActualCollapse.coefficientNorm b < t →
      ActualCollapse.coefficientNorm (a + b) < t

end LogicLineages.PersistentMarking.Paper16OrdinalNormAdditionTargetsV1
