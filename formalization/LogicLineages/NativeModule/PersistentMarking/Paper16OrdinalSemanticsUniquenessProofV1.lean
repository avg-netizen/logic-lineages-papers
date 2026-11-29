module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalSemanticsUniquenessTargetsV1

/-! Proof of the frozen ordinal-semantics uniqueness interface, SHA-256
3119b4dae5d025f9d68442f7a1b0e22764dd2f4a4452ebb87a31157885a98ba6. -/

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalSemanticsUniquenessProofV1

open Paper16RemainingOrdinalTargets
open Paper16OrdinalSemanticsUniquenessTargetsV1

theorem exact_OperationsUnique : OperationsUnique := by
  intro A B
  have hz : A.zero = B.zero := Subtype.ext (A.arithmetic.1.trans B.arithmetic.1.symm)
  have hs : A.successor = B.successor := by
    funext a
    exact Subtype.ext ((A.arithmetic.2.1 a).trans (B.arithmetic.2.1 a).symm)
  have ha : A.add = B.add := by
    funext a b
    exact Subtype.ext ((A.arithmetic.2.2.1 a b).2.trans (B.arithmetic.2.2.1 a b).2.symm)
  have hm : A.mul = B.mul := by
    funext a b
    exact Subtype.ext ((A.arithmetic.2.2.2 a b).2.trans (B.arithmetic.2.2.2 a b).2.symm)
  have hw : A.omega = B.omega :=
    Subtype.ext (A.omegaEquations.1.trans B.omegaEquations.1.symm)
  have ho : A.one = B.one :=
    Subtype.ext (A.omegaEquations.2.2.1.trans B.omegaEquations.2.2.1.symm)
  have hp : A.pow = B.pow := by
    funext a
    exact Subtype.ext ((A.omegaEquations.2.2.2.1 a).2.trans
      (B.omegaEquations.2.2.2.1 a).2.symm)
  have hf : A.fix = B.fix := by
    funext f z
    rw [A.omegaEquations.2.2.2.2 f z, B.omegaEquations.2.2.2.2 f z, hs, hw]
  exact ⟨hz, hs, ha, hm, hw, ho, hp, hf⟩

theorem exact_CollapseUnique : CollapseUnique := by
  intro A B
  obtain ⟨_, _, _, _, hw, _, hp, hf⟩ := exact_OperationsUnique A B
  simp only [OrdinalSemantics.collapse, hw, hp, hf]

theorem exact_EndpointUnique : EndpointUnique := by
  intro A B
  change A.collapse.psi ActualCollapse.actualEndpoint = B.collapse.psi ActualCollapse.actualEndpoint
  rw [exact_CollapseUnique A B]

theorem exact_SingleEndpointNormBridge : SingleEndpointNormBridge := by
  intro A
  constructor
  · intro norm B
    rw [exact_EndpointUnique B A]
    exact norm
  · intro norm
    exact norm A

#print axioms exact_OperationsUnique
#print axioms exact_CollapseUnique
#print axioms exact_EndpointUnique
#print axioms exact_SingleEndpointNormBridge

end LogicLineages.PersistentMarking.Paper16OrdinalSemanticsUniquenessProofV1
