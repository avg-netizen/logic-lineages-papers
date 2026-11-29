module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target 4910852f. The original repeated raw lambdas preserve
weak order of their leaves at the fixed physical binder list. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc refl symm)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenPackedNodeWeak)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp andI mp impI wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
  (statLambdaWrapRename exact_StatLambdaWrapRows exact_OpenStatLambdaWrapCons)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderSyntaxProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem useRow (binders a b q r : OTerm α)
    (held : D B Γ (orderRow binders a b))
    (left : D B Γ (statLambdaWrapGraph q binders a))
    (right : D B Γ (statLambdaWrapGraph r binders b)) :
    D B Γ (ltF q (suc r)) :=
  mp (mp (orderRowUse binders a b q r held) left) right

private theorem nilRow (a b : OTerm α) (weak : D B Γ (ltF a (suc b))) :
    D B Γ (orderRow z a b) := by
  apply orderRowIntro
  intro β j Δ q r keep
  simp only [orderClause,zRelabel]
  let aa := a.relabel j
  let bb := b.relabel j
  let P := statLambdaWrapGraph q z aa
  let Q := statLambdaWrapGraph r z bb
  let Ω := Q :: P :: Δ
  have good := renameInto weak j Δ keep
  simp only [orderRename,sucRelabel] at good
  apply impI
  apply impI
  obtain ⟨u⟩ := valueUnique statLambdaWrap aa q (Fin.cons z (Fin.cons aa Fin.elim0))
    ((exact_StatLambdaWrapRows B β Ω).1 aa) (show D B Ω P from wk hyp)
  obtain ⟨v⟩ := valueUnique statLambdaWrap bb r (Fin.cons z (Fin.cons bb Fin.elim0))
    ((exact_StatLambdaWrapRows B β Ω).1 bb) (show D B Ω Q from hyp)
  have bounded : D B Ω (ltF aa (suc bb)) := wk (wk good)
  obtain ⟨bound⟩ := bounded
  exact ⟨orderRight q (congSuc v) (orderLeft _ u bound)⟩

set_option maxHeartbeats 900000 in
private theorem consRow (binders d tail a b q r : OTerm α)
    (cell : D B Γ (consGraph binders d tail))
    (prior : D B Γ (orderRow tail a b))
    (left : D B Γ (statLambdaWrapGraph q binders a))
    (right : D B Γ (statLambdaWrapGraph r binders b)) : D B Γ (ltF q (suc r)) := by
  let goal := ltF q (suc r)
  apply exact_OpenStatLambdaWrapCons B α Γ binders d tail a q goal cell left
  intro β j Δ x keep downA eqA
  have cell' := renameInto cell j Δ keep
  rw [consGraphRename] at cell'
  have right' := renameInto right j Δ keep
  rw [statLambdaWrapRename] at right'
  apply exact_OpenStatLambdaWrapCons B β Δ (binders.relabel j) (d.relabel j) (tail.relabel j)
    (b.relabel j) (r.relabel j) (goal.relabel j) cell' right'
  intro γ k Ω y stay downB eqB
  let ren := k ∘ j
  let dd := d.relabel ren
  let xx := x.relabel k
  let qq := q.relabel ren
  let rr := r.relabel ren
  have keep' (p : Formula α) (hp : p ∈ Γ) : p.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p hp)
  have law := renameInto prior ren Ω keep'
  rw [orderRowRename] at law
  have first := renameInto downA k Ω stay
  rw [statLambdaWrapRename] at first
  have smaller := useRow (tail.relabel ren) (a.relabel ren) (b.relabel ren) xx y law
    (by simpa only [ren,Term.relabel_relabel,xx] using first)
    (by simpa only [ren,Term.relabel_relabel] using downB)
  have unchanged : D B Ω (ltF dd (suc dd)) := ⟨equalToNext (refl dd)⟩
  have both : D B Ω (ltF (rawLambdaTerm dd xx) (suc (rawLambdaTerm dd y))) :=
    exact_OpenPackedNodeWeak 2 B γ Ω [dd,xx] [dd,y] (.cons unchanged (.cons smaller .nil))
  have eA := renameInto eqA k Ω stay
  simp only [eqnRelabel,rawLambdaTerm,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil] at eA
  have leftEq : D B Ω (ID1Completion.InternalTagArithmeticSyntaxProof.eqn qq (rawLambdaTerm dd xx)) := by
    simpa only [qq,dd,xx,ren,Term.relabel_relabel,rawLambdaTerm] using eA
  have rightEq : D B Ω (ID1Completion.InternalTagArithmeticSyntaxProof.eqn rr (rawLambdaTerm dd y)) := by
    simpa only [rr,dd,ren,Term.relabel_relabel] using eqB
  obtain ⟨l⟩ := leftEq
  obtain ⟨r⟩ := rightEq
  obtain ⟨bound⟩ := both
  have result : D B Ω (ltF qq (suc rr)) :=
    ⟨orderRight qq (congSuc (symm r)) (orderLeft _ (symm l) bound)⟩
  simpa only [goal,orderRename,sucRelabel,ren,qq,rr,Term.relabel_relabel] using result

set_option maxHeartbeats 830000 in
theorem exact_OpenStatLambdaWrapWeak : OpenStatLambdaWrapWeak := by
  intro B α Γ binders a b q r weak left right
  let theta := orderMotive a b
  have base : D B Γ (atCode theta z) := by
    rw [orderMotiveCode]
    exact nilRow a b weak
  have step : D B Γ (constructors theta) := by
    apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody theta)
    let j : α → α ⊕ Fin 3 := Sum.inl
    let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
    let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
    let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
    let G := Γ.map (fun f => f.relabel j)
    let C := consGraph code d tail
    let I := orderRow tail (a.relabel j) (b.relabel j)
    change D B G (C.imp ((atIndex theta 2).imp (atIndex theta 0)))
    simp only [theta,orderMotiveIndex]
    apply impI
    apply impI
    apply orderRowIntro
    intro β k Ω x y keep
    have hc : D B (I :: C :: G) C := wk hyp
    have hi : D B (I :: C :: G) I := hyp
    have atCell := renameInto hc k Ω keep
    rw [consGraphRename] at atCell
    have earlier := renameInto hi k Ω keep
    rw [orderRowRename] at earlier
    simp only [orderClause]
    apply impI
    apply impI
    exact consRow (code.relabel k) (d.relabel k) (tail.relabel k)
      ((a.relabel j).relabel k) ((b.relabel j).relabel k) x y
      (wk (wk atCell)) (wk (wk earlier)) (wk hyp) hyp
  have result := actualOriginalListInductionAtCode B α Γ theta binders (andI base step)
  rw [orderMotiveCode] at result
  exact useRow binders a b q r result left right

#print axioms exact_OpenStatLambdaWrapWeak

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderProofV1
