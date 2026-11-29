module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportTargetsV1

/-! Actual CNF exponent conservation and the resulting addition support law.
No collapse identification or proof-theoretic bound is asserted. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportAdditionTargetsV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1

def CnfAdditionExponents : Prop :=
  ∀ a b e : O, e ∈ (CNF ω (a + b)).map Prod.fst →
    e ∈ (CNF ω a).map Prod.fst ∨ e ∈ (CNF ω b).map Prod.fst

def NormalSupportCnf : Prop :=
  ∀ a : O, normalSupport a =
    (CNF ω a).toFinset.biUnion (fun p => normalSupport p.1)

def NormalSupportAddition : Prop :=
  ∀ a b : O, normalSupport (a + b) ⊆ normalSupport a ∪ normalSupport b

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportAdditionTargetsV1
