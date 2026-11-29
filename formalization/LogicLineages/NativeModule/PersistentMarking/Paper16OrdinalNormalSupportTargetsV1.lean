module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalStrongCriticalSupportTargetsV1

/-! An explicit finite support from actual CNF and inverse Veblen coordinates.
The descent guards make the definition total. Subsequent proofs show that all
guards in the relevant normal-form branches hold. Operation laws and equality
with the source's canonical SC function are separate obligations. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportTargetsV1

open Ordinal
open scoped Ordinal

abbrev O := Ordinal.{0}

noncomputable def normalSupport (a : O) : Finset O := by
  classical
  exact if a = 0 then ∅ else if a ∈ Set.range gamma then {a}
    else if ω ^ a = a then
      (if h : invVeblen₁ a < a then normalSupport (invVeblen₁ a) else ∅) ∪
      (if h : invVeblen₂ a < a then normalSupport (invVeblen₂ a) else ∅)
    else (CNF ω a).toFinset.biUnion (fun p =>
      if h : p.1 < a then normalSupport p.1 else ∅)
termination_by a
decreasing_by all_goals assumption

def NormalSupportZero : Prop := normalSupport 0 = ∅

def NormalSupportCriticalRoot : Prop :=
  ∀ a : O, a ∈ Set.range gamma → normalSupport a = {a}

def NormalSupportElements : Prop :=
  ∀ a : O, ∀ g ∈ normalSupport a, g ∈ Set.range gamma ∧ g ≤ a

def NormalSupportGeneration : Prop :=
  ∀ (a : O) (H : Set O), 0 ∈ H →
    (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) →
    (∀ x ∈ H, ∀ y ∈ H, veblen x y ∈ H) →
    (∀ g ∈ normalSupport a, g ∈ H) → a ∈ H

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportTargetsV1
