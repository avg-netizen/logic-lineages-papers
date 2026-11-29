module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 a2ff2cf968c35dfe22010884039242edfaddde259ccf7ab0d89d886456cc46c6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc zRelabel sucRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1 (exact_OpenNumberedStampWindow)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelWindowProofV1 (exact_OpenLexicalLambdaParentWindow)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp impI mp wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsProofV1 (exact_OpenStatLambdaBodyWindows)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem labelRename {β : Type} (f t k bs es : OTerm α) (j : α → β) :
    (labelOutput f t k bs es).relabel j =
      labelOutput (f.relabel j) (t.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

private theorem retape (Q : Program 3) (ctx ty raw ty' raw' : OTerm α)
    (result : D B Γ (eqn ty ty')) (rawEq : D B Γ (eqn raw raw'))
    (held : D B Γ (windowAt Q ctx ty raw)) :
    D B Γ (windowAt Q ctx ty' raw') :=
  inputsTransport Q (suc z) ![ctx,ty,raw] ![ctx,ty',raw']
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases result (Fin.cases rawEq (fun k => Fin.elim0 k))) i) held

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem invoke (Q : Program 3) (cv : Program 1) (binders old new ctx ty q r : OTerm α)
    (row : D B Γ (wrappedWindowRow Q cv binders old new))
    (check : D B Γ (unary cv (suc z) ctx))
    (source : D B Γ (statLambdaWrapGraph q binders old))
    (target : D B Γ (statLambdaWrapGraph r binders new))
    (typed : D B Γ (windowAt Q ctx ty q)) :
    D B Γ (windowAt Q ctx ty r) :=
  mp (mp (mp (mp (rowUse Q cv binders old new ctx ty q r row) check) source) target) typed

set_option maxHeartbeats 780000 in
private theorem consWindow (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1)
    (decl : DeclarationTypeFit Decl)
    (headers : HeaderedSyntaxLeaf (zeroShiftSyntax (typedTermPrograms (fixed S K) F Decl DA R TV HV).syntaxGuard TV))
    (binders d tail old new ctx ty q r : OTerm α)
    (cell : D B Γ (consGraph binders d tail))
    (ih : D B Γ (wrappedWindowRow
      (lexicalFreshWindow (fixed S K) F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback)))
      (typedContextGuard TV) tail old new))
    (ok : D B Γ (unary (typedContextGuard TV) (suc z) ctx))
    (left : D B Γ (statLambdaWrapGraph q binders old))
    (right : D B Γ (statLambdaWrapGraph r binders new))
    (typed : D B Γ (windowAt
      (lexicalFreshWindow (fixed S K) F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))) ctx ty q)) :
    D B Γ (windowAt
      (lexicalFreshWindow (fixed S K) F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))) ctx ty r) := by
  let Q := lexicalFreshWindow (fixed S K) F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))
  let cv := typedContextGuard TV
  let goal := windowAt Q ctx ty r
  apply exact_OpenStatLambdaWrapCons B α Γ binders d tail old q goal cell left
  intro β j Δ u keep innerX qShape
  have cell' := renameInto cell j Δ keep
  rw [consGraphRename] at cell'
  have right' := renameInto right j Δ keep
  rw [statLambdaWrapRename] at right'
  apply exact_OpenStatLambdaWrapCons B β Δ (binders.relabel j) (d.relabel j) (tail.relabel j)
    (new.relabel j) (r.relabel j) (goal.relabel j) cell' right'
  intro γ k Ω v stay innerY rShape
  let ren := k ∘ j
  let keepAll := keepTwo keep stay
  let c := ctx.relabel ren
  let t := ty.relabel ren
  let dom := d.relabel ren
  let a := u.relabel k
  let b := v
  let p := q.relabel ren
  let p' := r.relabel ren
  have movedParent : D B Ω (windowAt Q c t p) := by
    simpa only [windowRename,c,t,p,Q] using renameInto typed ren Ω keepAll
  have sourceShape : D B Ω (eqn p (lambdaTerm dom a)) := by
    have h := renameInto (show D B Δ (eqn (q.relabel j) (lambdaTerm (d.relabel j) u)) from qShape) k Ω stay
    simpa only [eqnRelabel,lambdaRename,Term.relabel_relabel,p,dom,a,ren] using h
  have targetShape : D B Ω (eqn p' (lambdaTerm dom b)) := by
    have known : D B Ω (eqn ((r.relabel j).relabel k) (lambdaTerm ((d.relabel j).relabel k) v)) := rShape
    simpa only [p',dom,b,ren,Term.relabel_relabel] using known
  have sample := retape Q c t p t (lambdaTerm dom a) ⟨refl t⟩ sourceShape movedParent
  have contextOK : D B Ω (unary cv (suc z) c) := by
    simpa only [exchangeImageUnaryRename,sucRelabel,zRelabel,cv,c] using renameInto ok ren Ω keepAll
  have inherited := renameInto ih ren Ω keepAll
  rw [rowRename] at inherited
  have leftTail := renameInto innerX k Ω stay
  rw [statLambdaWrapRename] at leftTail
  have obtained : D B Ω (windowAt Q c t p') := by
    apply exact_OpenStatLambdaBodyWindows S K F Decl DA R TV HV fallback decl headers B γ Ω
      c t dom a a (windowAt Q c t p') contextOK sample sample
    intro δ m Ξ cod retain parentType pushed bodyWindow _
    let cc := c.relabel m
    let tt := t.relabel m
    let dd := dom.relabel m
    let aa := a.relabel m
    let bb := b.relabel m
    let ctx' := rawCons dd cc
    let arrow := rawCons dd cod
    let tail' := (tail.relabel ren).relabel m
    let old' := (old.relabel ren).relabel m
    let new' := (new.relabel ren).relabel m
    have progress := renameInto inherited m Ξ retain
    rw [rowRename] at progress
    have l := renameInto leftTail m Ξ retain
    rw [statLambdaWrapRename] at l
    have r := renameInto innerY m Ξ retain
    rw [statLambdaWrapRename] at r
    have movedLeft : D B Ξ (statLambdaWrapGraph aa tail' old') := by
      simpa only [aa,a,tail',old',ren,Term.relabel_relabel] using l
    have movedRight : D B Ξ (statLambdaWrapGraph bb tail' new') := by
      simpa only [bb,b,tail',new',ren,Term.relabel_relabel] using r
    have child := invoke Q cv tail' old' new' ctx' cod aa bb progress pushed movedLeft movedRight bodyWindow
    have sameParent : D B Ξ (windowAt Q cc tt (lambdaTerm dd aa)) := by
      simpa only [windowRename,lambdaRename,cc,tt,dd,aa] using renameInto sample m Ξ retain
    have sampleArrow := retape Q cc tt (lambdaTerm dd aa) arrow (lambdaTerm dd aa) parentType ⟨refl _⟩ sameParent
    have rebuilt := exact_OpenLexicalLambdaParentWindow S K F Decl DA R TV HV fallback decl headers
      B δ Ξ cc dd cod aa bb sampleArrow child
    have dest := renameInto targetShape m Ξ retain
    simp only [eqnRelabel,lambdaRename] at dest
    have result := retape Q cc arrow (lambdaTerm dd bb) tt (p'.relabel m) (parentType.map symm) (dest.map symm) rebuilt
    simpa only [windowRename,cc,tt] using result
  simpa only [goal,formulaRelabelComposition,windowRename,Term.relabel_relabel,ren,c,t,p'] using obtained

set_option maxHeartbeats 880000 in
theorem exact_OpenStatWrappedStampWindow : OpenStatWrappedStampWindow := by
  intro S K F Decl DA R TV HV fallback s Pl V Q decl headers B α Γ binders ctx ty head stored high stamp bs es q r
    ok left right typed
  let cv := typedContextGuard TV
  let old := labelOutput head stored high bs es
  let new := labelOutput head stored stamp bs es
  let theta := wrappedWindowMotive Q cv old new
  have base : D B Γ (atCode theta z) := by
    rw [atCodeRow]
    apply rowIntro
    intro β j Δ c t a b _
    simp only [wrappedWindowClause,zRelabel]
    apply impI
    apply impI
    apply impI
    apply impI
    let src := old.relabel j
    let dst := new.relabel j
    let source : Formula β := statLambdaWrapGraph a z src
    let target : Formula β := statLambdaWrapGraph b z dst
    let Ω := windowAt Q c t a :: target :: source :: unary cv (suc z) c :: Δ
    have sourceGraph : D B Ω (statLambdaWrapGraph a z src) := wk (wk hyp)
    have targetGraph : D B Ω (statLambdaWrapGraph b z dst) := wk hyp
    have nil := (exact_StatLambdaWrapRows B β Ω).1
    have srcEq := valueUnique statLambdaWrap a src (Fin.cons z (Fin.cons src Fin.elim0)) sourceGraph (nil src)
    have dstEq := valueUnique statLambdaWrap b dst (Fin.cons z (Fin.cons dst Fin.elim0)) targetGraph (nil dst)
    have before := retape Q c t a t src ⟨refl t⟩ srcEq hyp
    have original : D B Ω
        (windowAt Q c t (labelOutput (head.relabel j) (stored.relabel j) (high.relabel j) (bs.relabel j) (es.relabel j))) :=
      by simpa only [src,old,labelRename] using before
    have changed : D B Ω
        (windowAt Q c t (labelOutput (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j))) :=
      exact_OpenNumberedStampWindow S K F Decl DA R TV HV fallback decl headers
        B β Ω c t (head.relabel j) (stored.relabel j) (high.relabel j) (stamp.relabel j)
        (bs.relabel j) (es.relabel j) original
    have atDestination : D B Ω (windowAt Q c t dst) := by
      change D B Ω (windowAt Q c t ((labelOutput head stored stamp bs es).relabel j))
      rw [labelRename]
      exact changed
    exact retape (B := B) (Γ := Ω) Q c t dst t b ⟨refl t⟩ (dstEq.map symm) atDestination
  have step : D B Γ (constructors theta) := by
    apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody theta)
    let j : α → α ⊕ Fin 3 := Sum.inl
    let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
    let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
    let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
    let G := Γ.map (fun f => f.relabel j)
    let C := consGraph code d tail
    let I := wrappedWindowRow Q cv tail (old.relabel j) (new.relabel j)
    change D B G (C.imp ((atIndex theta 2).imp (atIndex theta 0)))
    simp only [theta,atIndexRow]
    apply impI
    apply impI
    apply rowIntro
    intro β k Ω c t a b retain
    let first := statLambdaWrapGraph a (code.relabel k) ((old.relabel j).relabel k)
    let second := statLambdaWrapGraph b (code.relabel k) ((new.relabel j).relabel k)
    let guard := unary cv (suc z) c
    let source := windowAt Q c t a
    let Δ := source :: second :: first :: guard :: Ω
    have cell : D B (I :: C :: G) C := wk hyp
    have inherited : D B (I :: C :: G) I := hyp
    have atCell := renameInto cell k Ω retain
    rw [consGraphRename] at atCell
    have atIH := renameInto inherited k Ω retain
    rw [rowRename] at atIH
    simp only [wrappedWindowClause]
    apply impI
    apply impI
    apply impI
    apply impI
    exact consWindow S K F Decl DA R TV HV fallback (B := B) (Γ := Δ) decl headers
      (code.relabel k) (d.relabel k) (tail.relabel k) ((old.relabel j).relabel k) ((new.relabel j).relabel k)
      c t a b (wk (wk (wk (wk atCell)))) (wk (wk (wk (wk atIH))))
      (wk (wk (wk hyp))) (wk (wk hyp)) (wk hyp) hyp
  have theoremAt := actualOriginalListInductionAtCode B α Γ theta binders (andI base step)
  rw [atCodeRow] at theoremAt
  exact invoke Q cv binders old new ctx ty q r theoremAt ok left right typed

#print axioms exact_OpenStatWrappedStampWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowProofV1
