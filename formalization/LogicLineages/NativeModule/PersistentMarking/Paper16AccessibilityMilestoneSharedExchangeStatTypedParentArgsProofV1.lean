module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeDefinitions

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedParentArgsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsProofV1 (exact_OpenStatParentArguments)

theorem exact_OpenStatTypedParentArgsAtEquations : OpenStatTypedParentArgsAtEquations := by
  intro S K F Decl DA R TV HV fallback s baseM Q Pl Pa V headers B α Γ ctx ty q r f stored stamp
    base extras g args goal source target left right use
  let a := labelOutput f stored (suc stamp) base extras
  let b := markInput g args
  have qa : D B Γ (windowAt Q ctx ty a) := by
    unfold windowAt windowTape
    exact inputsTransport Q (suc z) ![ctx,ty,q] ![ctx,ty,a]
      (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases left (fun k => Fin.elim0 k))) i) source
  have qb : D B Γ (windowAt Q ctx ty b) := by
    unfold windowAt windowTape
    exact inputsTransport Q (suc z) ![ctx,ty,r] ![ctx,ty,b]
      (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases right (fun k => Fin.elim0 k))) i) target
  exact exact_OpenStatParentArguments S K F Decl DA R TV HV fallback headers B α Γ ctx ty f stored stamp
    base extras g args goal qa qb use

#print axioms exact_OpenStatTypedParentArgsAtEquations

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedParentArgsProofV1
