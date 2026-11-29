module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalRecursiveComponentsTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.ActualCollapseDefinitions

/-! Reconstruct the unchanged hereditary base-Omega coefficient normal form
inside the actual recursive component hull. These are one direction of the
norm/hull comparison; no collapse equality or ID1 norm bound is assumed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalHullNormGenerationTargetsV2

open scoped Ordinal
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullOrderTargetsV1

def RecursiveHullPrincipalProduct : Prop :=
  ∀ a x b : Ordinal.{0}, x ∈ recursiveHull (Ordinal.omega 1) a → b ∈ recursiveHull (Ordinal.omega 1) a →
    Ordinal.omega0 ^ x * b ∈ recursiveHull (Ordinal.omega 1) a

def RecursiveHullOmegaMonomial : Prop :=
  ∀ a e c : Ordinal.{0}, e ∈ recursiveHull (Ordinal.omega 1) a → c ∈ recursiveHull (Ordinal.omega 1) a →
    (Ordinal.omega 1) ^ e * c ∈ recursiveHull (Ordinal.omega 1) a

def CountableCoefficientNorm : Prop :=
  ∀ b : Ordinal.{0}, b < (Ordinal.omega 1) → ActualCollapse.coefficientNorm b = b

def NormBoundHullGeneration : Prop :=
  ∀ a b : Ordinal.{0}, b < ActualOmegaTower.endpoint →
    ActualCollapse.coefficientNorm b < recursiveCollapse (Ordinal.omega 1) a →
    b ∈ recursiveHull (Ordinal.omega 1) a

end LogicLineages.PersistentMarking.Paper16OrdinalHullNormGenerationTargetsV2
