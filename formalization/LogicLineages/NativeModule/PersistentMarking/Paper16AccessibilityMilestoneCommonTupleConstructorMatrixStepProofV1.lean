module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixStepTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusFromSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixStepProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonContext)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1 (slotWitnessTag)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneCommonTupleConstructorMatrixChildProofV1 (exact_OpenActualConstructorMatrixChild)
open Paper16AccessibilityMilestoneCommonTupleConstructorMatrixAttachProofV1 (exact_OpenTypedConstructorMatrixAttach)
open Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusFromSourceProofV1 (exact_OpenActualTypedMatrixFocusFromSource)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1 (rawMatrixBefore rawMatrixOutput)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
  (exact_PreviousScopedRawMatrix rawMatrixOutputOpen rawMatrixOutputIntro rawMatrixOutputRename)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeProofV1 (exact_OpenConstructorSlotMatrixImages)
open Paper16AccessibilityMilestoneCommonTupleConstructorMatrixStepTargetsV2
attribute [local irreducible] programGraph

set_option maxHeartbeats 1200000 in
theorem exact_OpenActualConstructorMatrixStep : OpenActualConstructorMatrixStep := by
  intro S K F Decl DA R TV HV fallback leaf Qr s Pl Tg base V Va baseM Q C M Ann other old P
    decl headers A rawEq typeEq B α Γ strict numbered extras input freeType freeName depth src dst parsed
    parentTy head written stamp fixedField position left right ls rs a child b ma mb ml mr childTy w
    observedLeft observedRight localRoots mode argument scopeReport destination sourceLeft sourceRight
    imageLeft imageRight parseLeft parseRight focus annA annB childOwn smaller parentML parentMR aColumn bColumn
    leftColumn rightColumn earlier
  let goal := rawMatrixOutput strict A.raw dst parentTy observedLeft observedRight
  have childTape := exact_OpenActualConstructorMatrixChild S K F Decl DA R TV HV fallback leaf Qr decl headers
    A rawEq B α Γ numbered extras input depth src dst parsed parentTy head written stamp fixedField position
    left right ls rs a child b ma mb childTy localRoots argument scopeReport destination sourceLeft sourceRight
    parseLeft parseRight focus annA annB childOwn aColumn bColumn
  let Ctx := singletonContext Pl
  let v : Fin 12 → OTerm α := ![input,freeType,freeName,depth,src,dst,childTy,a,b,ma,mb,parsed]
  have facts : D B Γ (rawMatrixBefore Va Ctx Q M A.raw strict child v) :=
    andI mode (andI childTape.argument (andI scopeReport (andI destination
      (andI childTape.source (andI childTape.sourceWindow (andI childTape.leftColumn
        (andI childTape.rightColumn (andI childTape.leftWindow childTape.rightWindow))))))))
  have found : D B Γ (rawMatrixOutput strict A.raw dst childTy ma mb) :=
    exact_PreviousScopedRawMatrix Va Ctx Q M A.raw strict w child v smaller earlier facts
  have mappedFocus := exact_OpenActualTypedMatrixFocusFromSource S K F Decl DA R TV HV fallback M headers
    B α Γ input depth position left right ls rs a b ml mr ma mb dst childTy
    parseLeft parseRight focus leftColumn rightColumn aColumn bColumn childTape.leftWindow childTape.rightWindow
  apply exact_OpenConstructorSlotMatrixImages M B α Γ numbered extras input depth head written stamp fixedField
    left right ml mr observedLeft observedRight goal parentML parentMR leftColumn rightColumn
  intro β j Δ mf keep _fixedColumn leftEq rightEq
  have childResult := renameInto found j Δ keep
  rw [rawMatrixOutputRename] at childResult
  have leftWindow := renameInto imageLeft j Δ keep
  have rightWindow := renameInto imageRight j Δ keep
  rw [windowRename] at leftWindow rightWindow
  have focusedHere := renameInto mappedFocus j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at focusedHere
  apply rawMatrixOutputOpen strict A.raw (dst.relabel j) (childTy.relabel j)
    (ma.relabel j) (mb.relabel j) (goal.relabel j) childResult
  intro γ k Ω cert stay outcome
  have lq := renameInto leftWindow k Ω stay
  have rq := renameInto rightWindow k Ω stay
  rw [windowRename] at lq rq
  have le := renameInto leftEq k Ω stay
  have re := renameInto rightEq k Ω stay
  simp only [eqnRelabel,slotParentRename] at le re
  have focused := renameInto focusedHere k Ω stay
  simp only [programRename,tripleInputsRename,rawConsRename] at focused
  let Hraw := chosenH A.probes (sourceWindow K)
  let wrapped := constructorExt S K C A.contextGuard TV A.scalar Q A.least Hraw Qr old
  have same : A.raw = wrapped := by simpa only [wrapped,Hraw,typeEq] using rawEq
  have childRaw : D B Ω (rootMatrixResult strict wrapped ((dst.relabel j).relabel k)
      ((childTy.relabel j).relabel k) ((ma.relabel j).relabel k) cert ((mb.relabel j).relabel k)) := by
    rw [← same]
    exact outcome
  have lifted := exact_OpenTypedConstructorMatrixAttach S K s base Tg V TV baseM A.contextGuard A.scalar
    leaf Ann C Q A.least Hraw Qr B γ Ω strict numbered extras ((dst.relabel j).relabel k)
    ((parentTy.relabel j).relabel k) ((dst.relabel j).relabel k) ((childTy.relabel j).relabel k)
    ((head.relabel j).relabel k) ((written.relabel j).relabel k) ((stamp.relabel j).relabel k)
    (mf.relabel k) ((position.relabel j).relabel k) ((ml.relabel j).relabel k) ((mr.relabel j).relabel k)
    ((ma.relabel j).relabel k) ((mb.relabel j).relabel k) cert ((observedLeft.relabel j).relabel k)
    ((observedRight.relabel j).relabel k) lq rq le re focused childRaw
  have liftedActual : D B Ω (rootMatrixResult strict A.raw ((dst.relabel j).relabel k)
      ((parentTy.relabel j).relabel k) ((observedLeft.relabel j).relabel k)
      (contextWitness (slotWitnessTag numbered extras) ((position.relabel j).relabel k) cert)
      ((observedRight.relabel j).relabel k)) := by
    rw [same]
    exact lifted
  have done := rawMatrixOutputIntro strict A.raw ((dst.relabel j).relabel k) ((parentTy.relabel j).relabel k)
    ((observedLeft.relabel j).relabel k)
    (contextWitness (slotWitnessTag numbered extras) ((position.relabel j).relabel k) cert)
    ((observedRight.relabel j).relabel k) liftedActual
  simpa only [goal,rawMatrixOutputRename] using done
#print axioms exact_OpenActualConstructorMatrixStep
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixStepProofV1
