module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullInitialTargetsV1

/-! Parameter-set version of the source Cantorian hull, for the operators
used in Pohlers9.3–9.4. This is an actual intersection construction, not a
class of unproved closure axioms to be supplied by the norm theorem. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16PohlersOperatorTargetsV1

open Paper16PohlersHullTargetsV1

def seededSourceHull (Omega a : Ordinal.{0})
    (previous : ∀ b : Ordinal.{0}, b < a → Ordinal.{0}) (X : Set Ordinal.{0}) : Set Ordinal.{0} :=
  {x | ∀ H : Set Ordinal.{0}, sourceClosed Omega a previous H → X ⊆ H → x ∈ H}

def sourceOperator (Omega a : Ordinal.{0}) (X : Set Ordinal.{0}) : Set Ordinal.{0} :=
  seededSourceHull Omega a (fun b _ => sourceCollapse Omega b) X

def SeededSourceClosure : Prop :=
  ∀ (Omega a : Ordinal.{0}) (previous : ∀ b : Ordinal.{0}, b < a → Ordinal.{0}) (X : Set Ordinal.{0}),
    sourceClosed Omega a previous (seededSourceHull Omega a previous X) ∧
      X ⊆ seededSourceHull Omega a previous X

def SourceOperatorAbsorption : Prop :=
  ∀ (Omega a : Ordinal.{0}) (X Y : Set Ordinal.{0}),
    Y ⊆ sourceOperator Omega a X → sourceOperator Omega a Y ⊆ sourceOperator Omega a X

def SourceOperatorMonotone : Prop :=
  ∀ Omega a : Ordinal.{0}, Monotone (sourceOperator Omega a)

def SourceOperatorEmpty : Prop :=
  ∀ Omega a : Ordinal.{0}, sourceOperator Omega a ∅ =
    sourceHull Omega a (fun b _ => sourceCollapse Omega b)

def SourceOperatorIndexMonotone : Prop :=
  ∀ (Omega : Ordinal.{0}) (X : Set Ordinal.{0}), Monotone (fun a => sourceOperator Omega a X)

def SourceOperatorTransitive : Prop :=
  ∀ a : Ordinal.{0}, sourceOperator (Ordinal.omega 1) a ∅ ∩ Set.Iio (Ordinal.omega 1) =
    Set.Iio (sourceCollapse (Ordinal.omega 1) a)

end LogicLineages.PersistentMarking.Paper16PohlersOperatorTargetsV1
