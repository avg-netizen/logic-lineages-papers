module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorLiteralFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentParsersProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target 31fd118a. All physical frame opening and child typing
uses the actual selected programs. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsProofV1 (exact_OpenTypedConstructorLiteralParts)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleContextParentParsersProofV1 (exact_OpenActualContextParentParsers)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1 (exact_OpenTypedPairedAnnotation)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
  (boundedContextBelowRename boundedContextOutputRename)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
  (boundedContextBelow boundedContextOutput)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildRawProofV1 (exact_OpenContextChildWrappedRaw)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1 (exact_OpenContextFocusedChildWindows)
open Paper16AccessibilityMilestoneWrappedJoinedContextConstructorFuelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedContextConstructorLiteralFuelProofV1
  (exact_OpenContextConstructorFuelFromLiteral)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveWeak (x y : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (held : D B Γ (ltF x (suc y))) :
    D B Δ (ltF (x.relabel j) (suc (y.relabel j))) := by
  simpa only [orderRename,sucRelabel] using renameInto held j Δ keep

private theorem moveBit (P : Program 3) (x y z' : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (held : D B Γ (bit P ![x,y,z'])) :
    D B Δ (bit P ![x.relabel j,y.relabel j,z'.relabel j]) := by
  simpa only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto held j Δ keep

set_option Elab.async false in
set_option maxHeartbeats 1400000 in
theorem exact_OpenActualContextConstructorFuel : OpenActualContextConstructorFuel := by
  intro S K F Decl DA R TV HV fallback leaf Qr s Pl Tg base V Va baseM Q C Ann other old P decl headers
    A rawEq typeEq tag head arity slot kept kind B α Γ ctx ty q w r a child b n cap bound roots _sourceQ _targetQ
    oldAt fields paired smaller own qN rN nCap loop earlier
  let goal := boundedContextOutput A.raw ctx ty q r bound
  apply exact_OpenTypedPairedAnnotation Ann slot B α Γ q w r a b goal paired
  intro β j Δ childTy keep annA annB
  have fields1 := moveBit (frameFields head arity kept) q w r j Δ keep fields
  have pair1 := renameInto paired j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at pair1
  apply exact_OpenTypedConstructorLiteralParts Ann tag head arity slot kept kind B β Δ
    (q.relabel j) (w.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) (goal.relabel j) fields1 pair1
  intro numbered extras γ k Ω h written stamp fixedField position left right _tagEq stay qShape rShape focused
  let m := k ∘ j
  have all (φ : Formula α) (hφ : φ ∈ Γ) : φ.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep φ hφ)
  have raw2 := renameInto oldAt m Ω all
  simp only [programRename,fiveInputsRename,sucRelabel,zRelabel] at raw2
  apply exact_OpenActualContextParentParsers S K F Decl DA R TV HV fallback leaf headers B γ Ω numbered extras
    (ctx.relabel m) (ty.relabel m) (q.relabel m) (w.relabel m) (r.relabel m)
    h written stamp fixedField left right ((goal.relabel j).relabel k) raw2
    (by simpa only [m,Term.relabel_relabel] using qShape)
    (by simpa only [m,Term.relabel_relabel] using rShape)
  intro δ l Ξ ls rs onward leftWindow rightWindow parserL parserR
  let ren := l ∘ m
  have preserve (φ : Formula α) (hφ : φ ∈ Γ) : φ.relabel ren ∈ Ξ := by
    simpa only [ren,formulaRelabelComposition] using onward _ (all φ hφ)
  let c := ctx.relabel ren
  let t := ty.relabel ren
  let q' := q.relabel ren
  let r' := r.relabel ren
  let w' := w.relabel ren
  let a' := a.relabel ren
  let b' := b.relabel ren
  let i := position.relabel l
  let left' := left.relabel l
  let right' := right.relabel l
  let ct := (childTy.relabel k).relabel l
  let child' := child.relabel ren
  let n' := n.relabel ren
  let cap' := cap.relabel ren
  let bound' := bound.relabel ren
  have qS := renameInto qShape l Ξ onward
  have rS := renameInto rShape l Ξ onward
  simp only [eqnRelabel,slotParentRename,Term.relabel_relabel,m,ren,Function.comp_assoc] at qS rS
  have focus := renameInto focused l Ξ onward
  simp only [programRename,tripleInputsRename,rawConsRename,Term.relabel_relabel,m,ren,Function.comp_assoc] at focus
  have annotationA := renameInto (renameInto annA k Ω stay) l Ξ onward
  have annotationB := renameInto (renameInto annB k Ω stay) l Ξ onward
  simp only [unaryRename,Term.relabel_relabel,m,ren,Function.comp_assoc] at annotationA annotationB
  have sameQ : Q = joinedAuxiliaryWindow s base Tg V TV baseM := rfl
  have qQ : D B Ξ (windowAt Q c t
      (slotParent numbered extras (h.relabel l) (written.relabel l) (stamp.relabel l)
        (fixedField.relabel l) left')) := by
    rw [sameQ]
    simpa only [c,t,ren,Term.relabel_relabel] using leftWindow
  have rQ : D B Ξ (windowAt Q c t
      (slotParent numbered extras (h.relabel l) (written.relabel l) (stamp.relabel l)
        (fixedField.relabel l) right')) := by
    rw [sameQ]
    simpa only [c,t,ren,Term.relabel_relabel] using rightWindow
  have annLeft : D B Ξ (unary (annType F Decl) ct a') := by
    simpa only [Ann,ct,a',ren,m,Term.relabel_relabel,Function.comp_assoc] using annotationA
  have annRight : D B Ξ (unary (annType F Decl) ct b') := by
    simpa only [Ann,ct,b',ren,m,Term.relabel_relabel,Function.comp_assoc] using annotationB
  have physical := exact_OpenContextFocusedChildWindows S K F Decl DA R TV HV fallback decl headers
    B δ Ξ numbered extras c t (h.relabel l) (written.relabel l) (stamp.relabel l) (fixedField.relabel l)
    i left' right' ls rs a' b' ct qQ rQ parserL parserR focus annLeft annRight
  have actual := exact_OpenContextChildWrappedRaw S K F Decl DA R TV HV fallback leaf Qr A rawEq
    B δ Ξ c ct a' child' b' roots physical.2.1 physical.2.2 (moveBit _ a child b ren Ξ preserve own)
  have below := renameInto earlier ren Ξ preserve
  rw [boundedContextBelowRename] at below
  have less := renameInto smaller ren Ξ preserve
  rw [orderRename] at less
  have fuel := renameInto loop ren Ξ preserve
  rw [programRename,binaryInputsRename] at fuel
  let oldLiteral := selectedJoinedRaw s base Tg V TV baseM leaf (lambdaFallback other)
  have oldEq : old = oldLiteral := rfl
  let wrapped := constructorExt S K C A.contextGuard TV A.scalar
    (joinedAuxiliaryWindow s base Tg V TV baseM) A.least (chosenH A.probes (sourceWindow K)) Qr oldLiteral
  have equation : A.raw = wrapped := by
    rw [rawEq,typeEq,sameQ,oldEq]
  have childQLeft : D B Ξ (windowAt Q c ct a') := physical.2.1
  have childQRight : D B Ξ (windowAt Q c ct b') := physical.2.2
  rw [sameQ] at childQLeft childQRight
  have childRaw : D B Ξ (programGraph wrapped (suc z) ![c,ct,a',child',b']) := equation ▸ actual
  have before : D B Ξ (boundedContextBelow Q wrapped w') := equation ▸ below
  rw [sameQ] at before
  have checked := exact_OpenContextConstructorFuelFromLiteral S K s base Tg V TV baseM A.contextGuard A.scalar
    leaf Ann C Q A.least (chosenH A.probes (sourceWindow K)) Qr B δ Ξ numbered extras c t ct q' w' r'
    (h.relabel l) (written.relabel l) (stamp.relabel l) (fixedField.relabel l) i left' right' a' child'
    b' n' cap' bound' qS rS (by simpa only [sameQ] using qQ) (by simpa only [sameQ] using rQ) focus physical.1
    childQLeft childQRight childRaw
    less (moveWeak q n ren Ξ preserve qN) (moveWeak r n ren Ξ preserve rN) (moveWeak n cap ren Ξ preserve nCap)
    fuel before
  have sameBody : D B Ξ (boundedContextOutput A.raw c t q' r' bound') := equation.symm ▸ checked
  simpa only [goal,boundedContextOutputRename,c,t,q',r',bound',ren,m,Term.relabel_relabel,Function.comp_assoc]
    using sameBody

#print axioms exact_OpenActualContextConstructorFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorFuelProofV1
