module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnSyntaxProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameOpenPartsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen target SHA-256 9a9dd8f004ea7dcae0c684fb91c3e61f5ba26811b595c197e45dfa405ab6120d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralLambdaFrameOpenPartsProof (lambdaWitnessRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1 (exact_OpenLambdaOwnForward)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp impI mp wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnSyntaxProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem retape (P : Program 3) (a e b q w r : OTerm α)
    (one : D B Γ (eqn a q)) (two : D B Γ (eqn e w)) (three : D B Γ (eqn b r))
    (held : D B Γ (programGraph P (suc z) ![a,e,b])) :
    D B Γ (programGraph P (suc z) ![q,w,r]) :=
  inputsTransport P (suc z) ![a,e,b] ![q,w,r]
    (fun i => Fin.cases one (Fin.cases two (Fin.cases three (fun k => Fin.elim0 k))) i) held

private theorem useRow (P : Program 3) (binders a cert b q w r : OTerm α)
    (row : D B Γ (ownRow P binders a cert b))
    (left : D B Γ (statLambdaWrapGraph q binders a))
    (witness : D B Γ (statWitnessWrapGraph w binders cert))
    (right : D B Γ (statLambdaWrapGraph r binders b)) :
    D B Γ (programGraph P (suc z) ![q,w,r]) :=
  mp (mp (mp (ownRowUse P binders a cert b q w r row) left) witness) right

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem nilRow (P : Program 3) (a cert b : OTerm α)
    (held : D B Γ (programGraph P (suc z) ![a,cert,b])) :
    D B Γ (ownRow P z a cert b) := by
  apply ownRowIntro
  intro β j Δ q w r keep
  simp only [ownClause,zRelabel]
  let a' := a.relabel j
  let e' := cert.relabel j
  let b' := b.relabel j
  let Q := statLambdaWrapGraph q z a'
  let W := statWitnessWrapGraph w z e'
  let R := statLambdaWrapGraph r z b'
  let Ω := R :: W :: Q :: Δ
  have moved := renameInto held j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at moved
  apply impI
  apply impI
  apply impI
  have l := valueUnique statLambdaWrap a' q (Fin.cons z (Fin.cons a' Fin.elim0))
    ((exact_StatLambdaWrapRows B β Ω).1 a') (show D B Ω Q from wk (wk hyp))
  have m := valueUnique statWitnessWrap e' w (Fin.cons z (Fin.cons e' Fin.elim0))
    ((exact_StatWitnessWrapRows B β Ω).1 e') (show D B Ω W from wk hyp)
  have r' := valueUnique statLambdaWrap b' r (Fin.cons z (Fin.cons b' Fin.elim0))
    ((exact_StatLambdaWrapRows B β Ω).1 b') (show D B Ω R from hyp)
  exact retape P a' e' b' q w r l m r' (wk (wk (wk moved)))

set_option maxHeartbeats 800000 in
private theorem consEdge (P other : Program 3)
    (binders d tail a cert b q w r : OTerm α)
    (cell : D B Γ (consGraph binders d tail))
    (ih : D B Γ (ownRow (ownRun P (fullLambdaFallback other)) tail a cert b))
    (left : D B Γ (statLambdaWrapGraph q binders a))
    (certRun : D B Γ (statWitnessWrapGraph w binders cert))
    (right : D B Γ (statLambdaWrapGraph r binders b)) :
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc z) ![q,w,r]) := by
  let O := ownRun P (fullLambdaFallback other)
  let goal := programGraph O (suc z) ![q,w,r]
  apply exact_OpenStatLambdaWrapCons B α Γ binders d tail a q goal cell left
  intro β j Δ a' keep leftTail eqL
  have atCell := renameInto cell j Δ keep
  rw [consGraphRename] at atCell
  have atWitness := renameInto certRun j Δ keep
  rw [statWitnessWrapRename] at atWitness
  apply exact_OpenStatWitnessWrapCons B β Δ (binders.relabel j) (d.relabel j) (tail.relabel j)
    (cert.relabel j) (w.relabel j) (goal.relabel j) atCell atWitness
  intro γ k Ω e' stay certTail eqW
  let m := k ∘ j
  let preserve := keepTwo keep stay
  have atCell' := renameInto cell m Ω preserve
  rw [consGraphRename] at atCell'
  have atRight := renameInto right m Ω preserve
  rw [statLambdaWrapRename] at atRight
  apply exact_OpenStatLambdaWrapCons B γ Ω (binders.relabel m) (d.relabel m) (tail.relabel m)
    (b.relabel m) (r.relabel m) ((goal.relabel j).relabel k) atCell' atRight
  intro δ l Ξ b' retain rightTail eqR
  let ren := l ∘ m
  let every := keepTwo preserve retain
  let binder := d.relabel ren
  let u := (a'.relabel k).relabel l
  let v := e'.relabel l
  let code := tail.relabel ren
  let qs := q.relabel ren
  let ws := w.relabel ren
  let rs := r.relabel ren
  have prev := renameInto ih ren Ξ every
  rw [ownRowRename] at prev
  have lTail := renameInto (renameInto leftTail k Ω stay) l Ξ retain
  simp only [statLambdaWrapRename,Term.relabel_relabel] at lTail
  have wTail := renameInto certTail l Ξ retain
  simp only [statWitnessWrapRename,Term.relabel_relabel] at wTail
  have l' : D B Ξ (statLambdaWrapGraph u code (a.relabel ren)) := by
    simpa only [u,code,ren,m,Term.relabel_relabel,Function.comp_assoc] using lTail
  have w' : D B Ξ (statWitnessWrapGraph v code (cert.relabel ren)) := by
    simpa only [v,code,ren,m,Term.relabel_relabel,Function.comp_assoc] using wTail
  have r' : D B Ξ (statLambdaWrapGraph b' code (b.relabel ren)) := by
    simpa only [code,ren,Term.relabel_relabel] using rightTail
  have child := useRow O code (a.relabel ren) (cert.relabel ren) (b.relabel ren) u v b' prev l' w' r'
  have parent := exact_OpenLambdaOwnForward P other B δ Ξ binder u v b' z child
  have oldLeft : D B Δ (eqn (q.relabel j) (lambdaTerm (d.relabel j) a')) := eqL
  have lEq := renameInto (renameInto oldLeft k Ω stay) l Ξ retain
  simp only [eqnRelabel,lambdaRename,Term.relabel_relabel] at lEq
  have wEq := renameInto eqW l Ξ retain
  simp only [eqnRelabel,lambdaWitnessRename,Term.relabel_relabel] at wEq
  have rEq : D B Ξ (eqn ((r.relabel m).relabel l) (lambdaTerm ((d.relabel m).relabel l) b')) := eqR
  have final := retape O (lambdaTerm binder u) (lambdaWitnessTerm v) (lambdaTerm binder b') qs ws rs
    (by simpa only [qs,binder,u,ren,m,Term.relabel_relabel,Function.comp_assoc] using lEq.map symm)
    (by simpa only [ws,v,ren,m,Term.relabel_relabel,Function.comp_assoc] using wEq.map symm)
    (by simpa only [rs,binder,ren,Term.relabel_relabel] using rEq.map symm) parent
  simpa only [goal,ren,m,qs,ws,rs,formulaRelabelComposition,programRename,tripleInputsRename,
    sucRelabel,zRelabel,Term.relabel_relabel,Function.comp_assoc] using final

set_option maxHeartbeats 730000 in
theorem exact_OpenStatWrappedOwnRun : OpenStatWrappedOwnRun := by
  intro P other B α Γ binders q w r a cert b source witness target child
  let O := ownRun P (fullLambdaFallback other)
  let theta := ownMotive O a cert b
  have base : D B Γ (atCode theta z) := by
    rw [ownMotiveCode]
    exact nilRow O a cert b child
  have step : D B Γ (constructors theta) := by
    apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody theta)
    let j : α → α ⊕ Fin 3 := Sum.inl
    let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
    let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
    let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
    let G := Γ.map (fun f => f.relabel j)
    let C := consGraph code d tail
    let I := ownRow O tail (a.relabel j) (cert.relabel j) (b.relabel j)
    change D B G (C.imp ((atIndex theta 2).imp (atIndex theta 0)))
    simp only [theta,ownMotiveIndex]
    apply impI
    apply impI
    apply ownRowIntro
    intro β k Ω q' w' r' keep
    have cell : D B (I :: C :: G) C := wk hyp
    have ih : D B (I :: C :: G) I := hyp
    have c := renameInto cell k Ω keep
    rw [consGraphRename] at c
    have earlier := renameInto ih k Ω keep
    rw [ownRowRename] at earlier
    simp only [ownClause]
    apply impI
    apply impI
    apply impI
    exact consEdge P other (code.relabel k) (d.relabel k) (tail.relabel k)
      ((a.relabel j).relabel k) ((cert.relabel j).relabel k) ((b.relabel j).relabel k) q' w' r'
      (wk (wk (wk c))) (wk (wk (wk earlier))) (wk (wk hyp)) (wk hyp) hyp
  have result := actualOriginalListInductionAtCode B α Γ theta binders (andI base step)
  rw [ownMotiveCode] at result
  exact useRow O binders a cert b q w r result source witness target

#print axioms exact_OpenStatWrappedOwnRun

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnProofV1
