module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusDiagonalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1 (slotWitnessTag)
open Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardProofV1 (exact_OpenTypedConstructorLiteralWrappedRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1 (exact_OpenTypedFocusErase)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenProofV1 (exact_OpenCheckedFocusErase)
open Paper16AccessibilityMilestoneSharedExchangeContextFocusDiagonalProofV1 (exact_ContextFocusDiagonal)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parentCongruence (numbered extras : Bool) (head written stamp fixedField ml mr : OTerm α)
    (same : D B Γ (eqn ml mr)) :
    D B Γ (eqn (slotParent numbered extras head written stamp fixedField ml)
      (slotParent numbered extras head written stamp fixedField mr)) := by
  cases numbered with
  | false =>
    exact exact_PackedEndpointCongruence B α Γ 4 [head,ml] [head,mr]
      (.cons ⟨refl head⟩ (.cons same .nil))
  | true =>
    cases extras with
    | false =>
      exact exact_PackedEndpointCongruence B α Γ 5 [head,written,stamp,ml,fixedField]
        [head,written,stamp,mr,fixedField]
        (.cons ⟨refl head⟩ (.cons ⟨refl written⟩ (.cons ⟨refl stamp⟩ (.cons same (.cons ⟨refl fixedField⟩ .nil)))))
    | true =>
      exact exact_PackedEndpointCongruence B α Γ 5 [head,written,stamp,fixedField,ml]
        [head,written,stamp,fixedField,mr]
        (.cons ⟨refl head⟩ (.cons ⟨refl written⟩ (.cons ⟨refl stamp⟩ (.cons ⟨refl fixedField⟩ (.cons same .nil)))))

set_option maxHeartbeats 900000 in
theorem exact_OpenTypedConstructorMatrixAttach : OpenTypedConstructorMatrixAttach := by
  intro S K s base T V TV baseM cv i leaf Ann C W L Hraw Qr Q old wrapped B α Γ strict numbered extras
    ctx ty childCtx childTy head written stamp fixedField position ml mr ma mb cert left right
    leftQ rightQ leftEq rightEq focused outcome
  let fresh := contextWitness (slotWitnessTag numbered extras) position cert
  let child := programGraph wrapped (suc z) ![childCtx,childTy,ma,cert,mb]
  let parent := programGraph wrapped (suc z) ![ctx,ty,left,fresh,right]
  have lift (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (held : D B Δ child) : D B Δ parent := by
    have lq := exact_OpenStrictRetapeTypeAndRaw Q ctx ty ty left
      (slotParent numbered extras head written stamp fixedField ml) (suc z) ⟨refl ty⟩
      (leftEq.map (Derivation.weakening keep)) (leftQ.map (Derivation.weakening keep))
    have rq := exact_OpenStrictRetapeTypeAndRaw Q ctx ty ty right
      (slotParent numbered extras head written stamp fixedField mr) (suc z) ⟨refl ty⟩
      (rightEq.map (Derivation.weakening keep)) (rightQ.map (Derivation.weakening keep))
    have literal := exact_OpenTypedConstructorLiteralWrappedRaw S K s base T V TV baseM cv i leaf Ann
      C W L Hraw Qr B α Δ numbered extras ctx ty childCtx childTy head written stamp fixedField ml mr
      position ma cert mb held (focused.map (Derivation.weakening keep)) lq rq
    exact inputsTransport wrapped (suc z)
      ![ctx,ty,slotParent numbered extras head written stamp fixedField ml,fresh,
        slotParent numbered extras head written stamp fixedField mr] ![ctx,ty,left,fresh,right]
      (fun n => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩
        (Fin.cases ((leftEq.map (Derivation.weakening keep)).map symm)
          (Fin.cases ⟨refl fresh⟩ (Fin.cases ((rightEq.map (Derivation.weakening keep)).map symm)
            (fun noIndex => Fin.elim0 noIndex))))) n) literal
  cases strict with
  | true => exact lift Γ (fun _ h => h) outcome
  | false =>
    change D B Γ (eqn ma mb ⊔ child) at outcome
    change D B Γ (eqn left right ⊔ parent)
    let equal := eqn ma mb
    have first : D B (equal :: Γ) (eqn left right ⊔ parent) := by
      have focusedHere := wk (g := equal) focused
      have erased := exact_OpenTypedFocusErase Ann B α (equal :: Γ) ![position,ml,mr]
        (pairTerm ma mb) focusedHere
      have physical := exact_OpenCheckedFocusErase B α (equal :: Γ) ![position,ml,mr]
        (pairTerm ma mb) erased
      have lists := exact_ContextFocusDiagonal B α (equal :: Γ) position ml mr ma mb physical hyp
      obtain ⟨same⟩ := parentCongruence numbered extras head written stamp fixedField ml mr lists
      obtain ⟨beginning⟩ := wk (g := equal) leftEq
      obtain ⟨ending⟩ := wk (g := equal) rightEq
      exact ⟨orLeft (trans beginning (trans same (symm ending)))⟩
    have second : D B (child :: Γ) (eqn left right ⊔ parent) := by
      obtain ⟨held⟩ := lift (child :: Γ) (fun _ h => List.mem_cons_of_mem _ h) hyp
      exact ⟨orRight held⟩
    obtain ⟨both⟩ := outcome
    obtain ⟨a⟩ := first
    obtain ⟨b⟩ := second
    exact ⟨disjunctionElimination both (Derivation.implicationIntroduction a) (Derivation.implicationIntroduction b)⟩
#print axioms exact_OpenTypedConstructorMatrixAttach
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachProofV1
