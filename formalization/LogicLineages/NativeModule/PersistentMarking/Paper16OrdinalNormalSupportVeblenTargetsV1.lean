module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportTargetsV1

/-! Veblen operation laws for the explicit CNF support. These supply one
direction of the pending Cantorian closure comparison, without identifying
the manuscript collapse or invoking an ID1 norm theorem. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportVeblenTargetsV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1

def NormalSupportOmegaPower : Prop :=
  ∀ a : O, a < ω ^ a → normalSupport (ω ^ a) = normalSupport a

def NormalSupportVeblen : Prop :=
  ∀ x y : O, normalSupport (veblen x y) ⊆ normalSupport x ∪ normalSupport y

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportVeblenTargetsV1
