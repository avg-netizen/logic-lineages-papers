module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationSyntaxProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 ee03109bee4eeacaf3dcb99504a78f63a21e451bfb788e5a5f3440801fafc6b9. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationLambdaTerm)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp impI mp wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationSyntaxProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem useRow (Ann : Program 1) (binders leaf leafTy q ty : OTerm α)
    (row : D B Γ (annotationRow Ann binders leaf leafTy))
    (raw : D B Γ (statLambdaWrapGraph q binders leaf))
    (type : D B Γ (statTypeWrapGraph ty binders leafTy)) :
    D B Γ (unary Ann ty q) :=
  mp (mp (annotationRowUse Ann binders leaf leafTy q ty row) raw) type

private theorem nilRow (Ann : Program 1) (leaf leafTy : OTerm α)
    (held : D B Γ (unary Ann leafTy leaf)) : D B Γ (annotationRow Ann z leaf leafTy) := by
  apply annotationRowIntro
  intro β j Δ q ty keep
  simp only [annotationClause,zRelabel]
  let a := leaf.relabel j
  let b := leafTy.relabel j
  let raw := statLambdaWrapGraph q z a
  let type := statTypeWrapGraph ty z b
  let Ω := type :: raw :: Δ
  have moved := renameInto held j Δ keep
  rw [exchangeImageUnaryRename] at moved
  apply impI
  apply impI
  have rawEq := valueUnique statLambdaWrap a q (Fin.cons z (Fin.cons a Fin.elim0))
    ((exact_StatLambdaWrapRows B β Ω).1 a) (show D B Ω raw from wk hyp)
  have tyEq := valueUnique statTypeWrap b ty (Fin.cons z (Fin.cons b Fin.elim0))
    ((exact_StatTypeWrapRows B β Ω).1 b) (show D B Ω type from hyp)
  have read := exchangeImageUnaryTape Ann a q b rawEq (wk (wk moved))
  exact outputTransport Ann b ty ![q] tyEq read

set_option maxHeartbeats 790000 in
private theorem consAnnotation (F Decl : Program 1) (binders d tail leaf leafTy q ty : OTerm α)
    (cell : D B Γ (consGraph binders d tail))
    (ih : D B Γ (annotationRow (annType F Decl) tail leaf leafTy))
    (raw : D B Γ (statLambdaWrapGraph q binders leaf))
    (type : D B Γ (statTypeWrapGraph ty binders leafTy)) :
    D B Γ (unary (annType F Decl) ty q) := by
  let Ann := annType F Decl
  let goal := unary Ann ty q
  apply exact_OpenStatLambdaWrapCons B α Γ binders d tail leaf q goal cell raw
  intro β j Δ child keep rawTail qShape
  have movedCell := renameInto cell j Δ keep
  rw [consGraphRename] at movedCell
  have movedType := renameInto type j Δ keep
  rw [statTypeWrapRename] at movedType
  apply exact_OpenStatTypeWrapCons B β Δ (binders.relabel j) (d.relabel j) (tail.relabel j)
    (leafTy.relabel j) (ty.relabel j) (goal.relabel j) movedCell movedType
  intro γ k Ω cod stay typeTail typeShape
  let ren := k ∘ j
  let dom := d.relabel ren
  let ch := child.relabel k
  let q' := q.relabel ren
  let t' := ty.relabel ren
  let rest := tail.relabel ren
  have all (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f h)
  have prior := renameInto ih ren Ω all
  rw [annotationRowRename] at prior
  have nextRaw := renameInto rawTail k Ω stay
  rw [statLambdaWrapRename] at nextRaw
  have childRead := useRow Ann rest (leaf.relabel ren) (leafTy.relabel ren) ch cod prior
    (by simpa only [ch,rest,ren,Term.relabel_relabel] using nextRaw)
    (by simpa only [rest,ren,Term.relabel_relabel] using typeTail)
  have shape : D B Δ (eqn (q.relabel j) (lambdaTerm (d.relabel j) child)) := qShape
  have movedShape := renameInto shape k Ω stay
  simp only [eqnRelabel,lambdaRename,Term.relabel_relabel] at movedShape
  have parent := exact_AnnotationLambdaTerm F Decl B γ Ω dom ch cod childRead
  have aligned := exchangeImageUnaryTape Ann (lambdaTerm dom ch) q' (rawCons dom cod)
    (by simpa only [dom,ch,q',ren] using movedShape.map symm) parent
  have sameType : D B Ω (eqn (rawCons dom cod) t') := by
    simpa only [dom,t',ren,Term.relabel_relabel] using typeShape.map symm
  have done := outputTransport Ann (rawCons dom cod) t' ![q'] sameType aligned
  change D B Ω (((unary Ann ty q).relabel j).relabel k)
  rw [exchangeImageUnaryRename,exchangeImageUnaryRename]
  change D B Ω (programGraph Ann ((ty.relabel j).relabel k) ![(q.relabel j).relabel k])
  simpa only [ren,q',t',Term.relabel_relabel] using done

set_option maxHeartbeats 810000 in
theorem exact_OpenStatWrappedAnnotation : OpenStatWrappedAnnotation := by
  intro F Decl B α Γ binders q ty leaf leafTy raw type annotated
  let Ann := annType F Decl
  let theta := annotationMotive Ann leaf leafTy
  have base : D B Γ (atCode theta z) := by
    rw [annotationMotiveCode]
    exact nilRow Ann leaf leafTy annotated
  have step : D B Γ (constructors theta) := by
    apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody theta)
    let j : α → α ⊕ Fin 3 := Sum.inl
    let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
    let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
    let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
    let G := Γ.map (fun f => f.relabel j)
    let C := consGraph code d tail
    let I := annotationRow Ann tail (leaf.relabel j) (leafTy.relabel j)
    change D B G (C.imp ((atIndex theta 2).imp (atIndex theta 0)))
    simp only [theta,annotationMotiveIndex]
    apply impI
    apply impI
    apply annotationRowIntro
    intro β k Ω q' t' keep
    have hc : D B (I :: C :: G) C := wk hyp
    have hi : D B (I :: C :: G) I := hyp
    have atCell := renameInto hc k Ω keep
    rw [consGraphRename] at atCell
    have earlier := renameInto hi k Ω keep
    rw [annotationRowRename] at earlier
    simp only [annotationClause]
    apply impI
    apply impI
    exact consAnnotation F Decl (code.relabel k) (d.relabel k) (tail.relabel k)
      ((leaf.relabel j).relabel k) ((leafTy.relabel j).relabel k) q' t'
      (wk (wk atCell)) (wk (wk earlier)) (wk hyp) hyp
  have result := actualOriginalListInductionAtCode B α Γ theta binders (andI base step)
  rw [annotationMotiveCode] at result
  exact useRow Ann binders leaf leafTy q ty result raw type

#print axioms exact_OpenStatWrappedAnnotation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationProofV1
