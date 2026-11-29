module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorTargetsV1

/-! Countable finite-stage implementation of parameterized source hulls.
The seeds include the finite canonical components of every parameter. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16PohlersOperatorCountableTargetsV1

open Paper16PohlersHullTargetsV1 Paper16PohlersOperatorTargetsV1
open Paper16OrdinalNormalSupportTargetsV1 Paper16OrdinalHullTargetsV1

def parameterComponents (X : Set Ordinal.{0}) : Set Ordinal.{0} :=
  ⋃ x ∈ X, (normalSupport x : Set Ordinal.{0})

noncomputable def parameterStage (Omega a : Ordinal.{0}) (X : Set Ordinal.{0}) : Nat → Set Ordinal.{0}
  | 0 => insert 0 (insert Omega (parameterComponents X))
  | n + 1 => hullStep a (fun b _ => sourceCollapse Omega b) (parameterStage Omega a X n)

noncomputable def parameterHull (Omega a : Ordinal.{0}) (X : Set Ordinal.{0}) : Set Ordinal.{0} :=
  ⋃ n : Nat, parameterStage Omega a X n

def ParameterHullClosure : Prop :=
  ∀ (Omega a : Ordinal.{0}) (X : Set Ordinal.{0}),
    HullClosed Omega a (fun b _ => sourceCollapse Omega b) (parameterHull Omega a X) ∧
      parameterComponents X ⊆ parameterHull Omega a X

def ParameterHullSource : Prop :=
  ∀ Omega : Ordinal.{0}, Omega ∈ Set.range Ordinal.gamma →
    ∀ (a : Ordinal.{0}) (X : Set Ordinal.{0}),
      sourceClosed Omega a (fun b _ => sourceCollapse Omega b) (parameterHull Omega a X) ∧
      X ⊆ parameterHull Omega a X

def ParameterHullCountable : Prop :=
  ∀ (Omega a : Ordinal.{0}) (X : Set Ordinal.{0}), X.Countable → (parameterHull Omega a X).Countable

def SourceOperatorCountable : Prop :=
  ∀ Omega : Ordinal.{0}, Omega ∈ Set.range Ordinal.gamma →
    ∀ (a : Ordinal.{0}) (X : Set Ordinal.{0}), X.Countable → (sourceOperator Omega a X).Countable

end LogicLineages.PersistentMarking.Paper16PohlersOperatorCountableTargetsV1
