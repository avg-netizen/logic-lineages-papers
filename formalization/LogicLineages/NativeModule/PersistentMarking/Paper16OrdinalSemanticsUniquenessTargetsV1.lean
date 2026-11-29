module

public import LogicLineages.NativeModule.PersistentMarking.Paper16RemainingOrdinalTargets

/-! Frozen before proof, 28 November 2026. The ordinal-analysis input is stated
for one concrete arithmetic semantics in published sources. These targets
identify the operations and collapse endpoint of any two solutions of the
paper's arithmetic equations, then transport that one endpoint norm theorem
to the existing universally quantified interface. No Bachmann--Howard
identification or inductive-norm bound is asserted as a theorem here. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalSemanticsUniquenessTargetsV1

open Paper16RemainingOrdinalTargets

def OperationsUnique : Prop :=
  ∀ A B : OrdinalSemantics,
    A.zero = B.zero ∧ A.successor = B.successor ∧ A.add = B.add ∧ A.mul = B.mul ∧
    A.omega = B.omega ∧ A.one = B.one ∧ A.pow = B.pow ∧ A.fix = B.fix

def CollapseUnique : Prop :=
  ∀ A B : OrdinalSemantics, A.collapse = B.collapse

def EndpointUnique : Prop :=
  ∀ A B : OrdinalSemantics, A.endpointValue = B.endpointValue

def SingleEndpointNormBridge : Prop :=
  ∀ A : OrdinalSemantics,
    ExternalOrdinalInterfaceID1Targets.NormTheorem A.endpointValue ↔ NormAtActualEndpoint

end LogicLineages.PersistentMarking.Paper16OrdinalSemanticsUniquenessTargetsV1
