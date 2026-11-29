module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1

/-! Typed constructor frame attachment for a genuinely fresh child result,
including the general equality branch. The original raw machine is retained. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1 (slotWitnessTag)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)

def OpenTypedConstructorMatrixAttach : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (s : Settings) (base : Program 2)
    (T V TV baseM cv i : Program 1) (leaf : Nat → Program 3) (Ann : Program 1)
    (C W L : Program 3) (Hraw : Program 2) (Qr : ConstructorPrograms),
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let old := selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback (headOther (typedConstructorFrames Ann)))
    let wrapped := constructorExt S K C cv TV i W L Hraw Qr old
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (strict numbered extras : Bool)
      (ctx ty childCtx childTy head written stamp fixedField position ml mr ma mb cert left right : OTerm α),
      D B Γ (windowAt Q ctx ty left) → D B Γ (windowAt Q ctx ty right) →
      D B Γ (eqn left (slotParent numbered extras head written stamp fixedField ml)) →
      D B Γ (eqn right (slotParent numbered extras head written stamp fixedField mr)) →
      D B Γ (programGraph (typedFocus Ann) (rawCons ma mb) ![position,ml,mr]) →
      D B Γ (rootMatrixResult strict wrapped childCtx childTy ma cert mb) →
      D B Γ (rootMatrixResult strict wrapped ctx ty left
        (contextWitness (slotWitnessTag numbered extras) position cert) right)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachTargetsV1
