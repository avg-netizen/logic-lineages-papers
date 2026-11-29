module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenTargetsV1

/-! The recurrences of Pohlers 9.3.5, with normal-form summands represented
by actual CNF pairs. A positive finite coefficient repeats the same principal
summand and therefore has no effect on its finite set of components. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalCanonicalSupportTargetsV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1

def ComponentRecurrences (F : O → Finset O) : Prop :=
  F 0 = ∅ ∧
  (∀ a : O, a ∈ Set.range gamma → F a = {a}) ∧
  (∀ x y : O, x < veblen x y → y < veblen x y →
    F (veblen x y) = F x ∪ F y) ∧
  (∀ a : O, F a = (CNF ω a).toFinset.biUnion (fun p => F (ω ^ p.1)))

def CanonicalSupportLaws : Prop := ComponentRecurrences normalSupport

def CanonicalSupportUniqueness : Prop :=
  ∀ F : O → Finset O, ComponentRecurrences F → F = normalSupport

end LogicLineages.PersistentMarking.Paper16OrdinalCanonicalSupportTargetsV1
