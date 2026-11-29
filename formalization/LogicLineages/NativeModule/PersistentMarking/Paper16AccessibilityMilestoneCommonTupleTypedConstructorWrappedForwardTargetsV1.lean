module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof

/-! A known original child edge lifts through all three constructor list
contexts using the actual focus report and both actual parent Q windows. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (framesWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)

def slotWitnessTag (numbered extras : Bool) : Nat := if numbered then if extras then 4 else 3 else 2

def OpenTypedConstructorLiteralWrappedRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (s : Settings) (base : Program 2)
    (T V TV M cv i : Program 1) (leaf : Nat → Program 3) (Ann : Program 1) (C W L : Program 3)
    (Hraw : Program 2) (Qc : ConstructorPrograms),
    let other := headOther (typedConstructorFrames Ann)
    let Q := joinedAuxiliaryWindow s base T V TV M
    let old := selectedJoinedRaw s base T V TV M leaf (lambdaFallback other)
    let wrapped := constructorExt S K C cv TV i W L Hraw Qc old
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (numbered extras : Bool) (ctx ty childCtx childTy head written stamp fixed left right position a child b : OTerm α),
      let q := slotParent numbered extras head written stamp fixed left
      let r := slotParent numbered extras head written stamp fixed right
      let w := contextWitness (slotWitnessTag numbered extras) position child
      D B Γ (programGraph wrapped (suc z) ![childCtx,childTy,a,child,b]) →
      D B Γ (programGraph (typedFocus Ann) (NumberedWindowInternalSparsePathEnvelopeTargets.rawCons a b) ![position,left,right]) →
      D B Γ (windowAt Q ctx ty q) →
      D B Γ (windowAt Q ctx ty r) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1
