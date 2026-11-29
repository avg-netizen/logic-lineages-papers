module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormVeblenTargetsV1

/-! Reverse comparison for the unchanged manuscript coefficient norm,
then equality of its actual collapse with the independently built hull. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalHullNormEqualityTargetsV1

open ActualCollapse Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1
open Paper16OrdinalSemanticsGammaTargetsV1 Paper16RemainingOrdinalTargets

def normEnvelope (t : Ordinal.{0}) : Set Ordinal.{0} :=
  {a | a < ActualOmegaTower.endpoint → coefficientNorm a < t}

def NormEnvelopeClosed : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma → t < Ordinal.omega 1 →
    ∀ a : Ordinal.{0}, a ≤ ActualOmegaTower.endpoint →
      ∀ previous : ∀ b : Ordinal.{0}, b < a → Ordinal.{0},
        (∀ b h, coefficientNorm b < t → previous b h < t) →
        HullClosed (Ordinal.omega 1) a previous (normEnvelope t)

def HullCollapseOrdinaryUpper : Prop :=
  ∀ a : ActualIndex, recursiveCollapse (Ordinal.omega 1) a.val ≤ ordinaryCollapse a

def OrdinaryHullEquality : Prop :=
  ∀ a : ActualIndex, ordinaryCollapse a = recursiveCollapse (Ordinal.omega 1) a.val

def SemanticsHullCollapse : Prop :=
  ∀ (A : OrdinalSemantics) (a : ActualIndex), A.collapse.psi a = recursiveCollapse (Ordinal.omega 1) a.val

def SemanticsHullEndpoint : Prop :=
  ∀ A : OrdinalSemantics, A.endpointValue = recursiveCollapse (Ordinal.omega 1) ActualOmegaTower.endpoint

end LogicLineages.PersistentMarking.Paper16OrdinalHullNormEqualityTargetsV1
