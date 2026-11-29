module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameMatrixStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorMatrixStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameMatrixStepProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (RootMatrixTape)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1 (rootMatrixTapeRename)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1 (rawMatrixBelow rawMatrixOutput)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1 (rawMatrixBelowRename rawMatrixOutputRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonContext)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open Paper16AccessibilityMilestoneCommonTupleConstructorMatrixStepProofV1 (exact_OpenActualConstructorMatrixStep)
open Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsProofV1 (exact_OpenTypedConstructorLiteralParts)
open Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesProofV1 (exact_OpenConstructorInputQueries)
open Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserProofV1 (exact_OpenActualConstructorArgsParser)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1 (exact_OpenTypedPairedAnnotation)
open Paper16AccessibilityMilestoneCommonTupleConstructorFrameMatrixStepTargetsV1
attribute [local irreducible] programGraph

private theorem modeRename {α β : Type} (strict : Bool) (input freeType freeName : OTerm α) (j : α → β) :
    (if strict then eqn input (namedTerm 0 freeType freeName) else eqn z z).relabel j =
      (if strict then eqn (input.relabel j) (namedTerm 0 (freeType.relabel j) (freeName.relabel j)) else eqn z z) := by
  cases strict <;> simp only [Bool.false_eq_true,if_false,if_true,eqnRelabel,namedRename,zRelabel]

private structure FrameFacts (Va Ann : Program 1) (Ctx : Program 4) (Q M : Program 3)
    (raw : Program 5) (own : Program 3) (head arity slot : Nat) (kept : List Nat) (strict : Bool)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (v : Fin 16 → OTerm α) : Prop where
  mode : D B Γ (if strict then eqn (v 0) (namedTerm 0 (v 1) (v 2)) else eqn z z)
  context : D B Γ (matrixContextAt Ctx (v 0) (v 3) (v 4) (v 5))
  parser : D B Γ (parserGraph (suc (v 12)) (v 5))
  tape : RootMatrixTape B Γ Va Q M raw (v 0) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
  rightSource : D B Γ (windowAt Q (v 4) (v 6) (v 9))
  fields : D B Γ (bit (frameFields head arity kept) ![v 7,v 8,v 9])
  pair : D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons (v 13) (v 15)) ![v 7,v 8,v 9])
  smaller : D B Γ (ltF (v 14) (v 8))
  childOwn : D B Γ (bit own ![v 13,v 14,v 15])
  earlier : D B Γ (rawMatrixBelow Va Ctx Q M raw strict (v 8))

private theorem FrameFacts.move {Va Ann : Program 1} {Ctx : Program 4} {Q M : Program 3}
    {raw : Program 5} {own : Program 3} {head arity slot : Nat} {kept : List Nat} {strict : Bool}
    {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)} {v : Fin 16 → OTerm α}
    (f : FrameFacts Va Ann Ctx Q M raw own head arity slot kept strict B Γ v)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) :
    FrameFacts Va Ann Ctx Q M raw own head arity slot kept strict B Δ (fun i => (v i).relabel j) := by
  constructor
  · simpa only [modeRename] using renameInto f.mode j Δ keep
  · simpa only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel]
      using renameInto f.context j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto f.parser j Δ keep
  · exact rootMatrixTapeRename Va Q M raw (v 0) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) j Δ keep f.tape
  · simpa only [windowRename] using renameInto f.rightSource j Δ keep
  · exact moveBit _ (v 7) (v 8) (v 9) j Δ keep f.fields
  · simpa only [programRename,tripleInputsRename,rawConsRename] using renameInto f.pair j Δ keep
  · simpa only [orderRename] using renameInto f.smaller j Δ keep
  · exact moveBit own (v 13) (v 14) (v 15) j Δ keep f.childOwn
  · simpa only [rawMatrixBelowRename] using renameInto f.earlier j Δ keep


private theorem parentColumn (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth source target image : OTerm α) (same : D B Γ (eqn source target))
    (held : D B Γ (matrixColumnReport true M input depth source image)) :
    D B Γ (matrixColumnReport true M input depth target image) := by
  change D B Γ (programGraph (singletonMatrixValue M) (suc image) ![input,depth,target])
  exact inputsTransport (singletonMatrixValue M) (suc image) ![input,depth,source] ![input,depth,target]
    (fun i => Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases same (fun noIndex => Fin.elim0 noIndex))) i) held

set_option maxHeartbeats 1800000 in
theorem exact_OpenActualConstructorFrameMatrixStep : OpenActualConstructorFrameMatrixStep := by
  intro S K F Decl DA R TV HV fallback leaf Qr s Pl Tg base V Va baseM Q C M Ann other old P
    decl headers A rawEq typeEq tag head arity slot kept kind B α Γ strict
    input freeType freeName depth src dst ty q w r imageL imageR parsed a child b
    localRoots mode context destination tape rightSource fields pair lower childOwn earlier
  let own := NumberedWindowInternalSparseRawRun.ownRun P
    (NumberedWindowInternalLiteralLambdaContextOwnRunProof.fullLambdaFallback other)
  let Ctx := singletonContext Pl
  let v : Fin 16 → OTerm α := ![input,freeType,freeName,depth,src,dst,ty,q,w,r,imageL,imageR,parsed,a,child,b]
  have facts : FrameFacts Va Ann Ctx Q M A.raw own head arity slot kept strict B Γ v :=
    ⟨mode,context,destination,tape,rightSource,fields,pair,lower,childOwn,earlier⟩
  let goal := rawMatrixOutput strict A.raw dst ty imageL imageR
  apply exact_OpenTypedPairedAnnotation Ann slot B α Γ q w r a b goal pair
  intro β j Δ childTy keep annA annB
  let v1 : Fin 16 → OTerm β := fun i => (v i).relabel j
  have f1 : FrameFacts Va Ann Ctx Q M A.raw own head arity slot kept strict B Δ v1 :=
    FrameFacts.move facts j Δ keep
  apply exact_OpenTypedConstructorLiteralParts Ann tag head arity slot kept kind B β Δ
    (v1 7) (v1 8) (v1 9) (v1 13) (v1 15) (goal.relabel j) f1.fields f1.pair
  intro numbered extras γ k Ω h written stamp fixedField position left right _tagEq stay sourceEq targetEq focused
  let v2 : Fin 16 → OTerm γ := fun i => (v1 i).relabel k
  have f2 : FrameFacts Va Ann Ctx Q M A.raw own head arity slot kept strict B Ω v2 :=
    FrameFacts.move f1 k Ω stay
  have annotationA := renameInto annA k Ω stay
  have annotationB := renameInto annB k Ω stay
  rw [unaryRename] at annotationA annotationB
  have sourceL : D B Ω (windowAt Q (v2 4) (v2 6)
      (slotParent numbered extras h written stamp fixedField left)) :=
    exact_OpenStrictRetapeTypeAndRaw Q (v2 4) (v2 6) (v2 6) (v2 7)
      (slotParent numbered extras h written stamp fixedField left) (suc z) ⟨refl (v2 6)⟩ sourceEq f2.tape.sourceWindow
  have sourceR : D B Ω (windowAt Q (v2 4) (v2 6)
      (slotParent numbered extras h written stamp fixedField right)) :=
    exact_OpenStrictRetapeTypeAndRaw Q (v2 4) (v2 6) (v2 6) (v2 9)
      (slotParent numbered extras h written stamp fixedField right) (suc z) ⟨refl (v2 6)⟩ targetEq f2.rightSource
  have parserL := exact_OpenActualConstructorArgsParser S K F Decl DA R TV HV fallback headers
    B γ Ω numbered extras (v2 4) (v2 6) h written stamp fixedField left sourceL
  have parserR := exact_OpenActualConstructorArgsParser S K F Decl DA R TV HV fallback headers
    B γ Ω numbered extras (v2 4) (v2 6) h written stamp fixedField right sourceR
  apply exact_OpenConstructorInputQueries M B γ Ω (v2 0) (v2 3) (v2 13) (v2 15) left right
    ((goal.relabel j).relabel k) parserL parserR
  intro δ l Ξ ls rs outputs onward parseL parseR columns
  let v3 : Fin 16 → OTerm δ := fun i => (v2 i).relabel l
  have f3 : FrameFacts Va Ann Ctx Q M A.raw own head arity slot kept strict B Ξ v3 :=
    FrameFacts.move f2 l Ξ onward
  have annLeft := renameInto annotationA l Ξ onward
  have annRight := renameInto annotationB l Ξ onward
  rw [unaryRename] at annLeft annRight
  have focus := renameInto focused l Ξ onward
  simp only [programRename,tripleInputsRename,rawConsRename] at focus
  have parentL := renameInto sourceL l Ξ onward
  have parentR := renameInto sourceR l Ξ onward
  simp only [windowRename,slotParentRename] at parentL parentR
  have eqL := renameInto sourceEq l Ξ onward
  have eqR := renameInto targetEq l Ξ onward
  simp only [eqnRelabel,slotParentRename] at eqL eqR
  have mappedParentL := parentColumn M B δ Ξ (v3 0) (v3 3) (v3 7)
    (slotParent numbered extras (h.relabel l) (written.relabel l) (stamp.relabel l)
      (fixedField.relabel l) (left.relabel l)) (v3 10) eqL f3.tape.leftColumn
  have mappedParentR := parentColumn M B δ Ξ (v3 0) (v3 3) (v3 9)
    (slotParent numbered extras (h.relabel l) (written.relabel l) (stamp.relabel l)
      (fixedField.relabel l) (right.relabel l)) (v3 11) eqR f3.tape.rightColumn
  have result := exact_OpenActualConstructorMatrixStep S K F Decl DA R TV HV fallback leaf Qr decl headers
    A rawEq typeEq B δ Ξ strict numbered extras (v3 0) (v3 1) (v3 2) (v3 3) (v3 4) (v3 5) (v3 12) (v3 6)
    (h.relabel l) (written.relabel l) (stamp.relabel l) (fixedField.relabel l) (position.relabel l)
    (left.relabel l) (right.relabel l) ls rs (v3 13) (v3 14) (v3 15)
    (outputs 0) (outputs 1) (outputs 2) (outputs 3) ((childTy.relabel k).relabel l) (v3 8) (v3 10) (v3 11)
    localRoots f3.mode f3.tape.argument f3.context f3.parser parentL parentR f3.tape.leftWindow f3.tape.rightWindow
    parseL parseR focus annLeft annRight f3.childOwn f3.smaller mappedParentL mappedParentR
    (columns 0) (columns 1) (columns 2) (columns 3) f3.earlier
  simp only [goal,rawMatrixOutputRename]
  exact result
#print axioms exact_OpenActualConstructorFrameMatrixStep
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameMatrixStepProofV1
