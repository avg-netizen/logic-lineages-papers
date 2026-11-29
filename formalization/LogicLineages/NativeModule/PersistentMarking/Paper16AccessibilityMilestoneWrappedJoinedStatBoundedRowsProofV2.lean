module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPositivePrependProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionFinishSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target d170eb0d. Base and successor retain the literal
accepted cons path at the same stage of the original bound scan. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedRowsProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft rightSuccessor strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (addSucc addZero congSuc refl trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonCoreProof (fromCalls)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons hopCodeTerm)
open NumberedWindowInternalSparsePositiveHeadDecompositionFinishSyntaxProof (positiveRename)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (positiveAt)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1 (exact_OpenStatRepeatZero exact_OpenStatRepeatStep)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp andI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1 (boundedPositive)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2 (BoundedLowerOneInScope)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1 (boundedRename boundedIntro boundedCases)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV2
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (moveStamp stampRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (StampLeastInScope stampLeast)
open Paper16AccessibilityMilestoneWrappedJoinedStatPositivePrependProofV1 (exact_OpenStatPositivePrependLiteral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

theorem baseRow (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low dst top H : OTerm α)
    (one : BoundedLowerOneInScope B Γ observer raw L c t f u bs es top H)
    (endLeast : D B Γ (stampLeast observer c t f u bs es low dst)) :
    D B Γ (boundedAt observer raw L c t f u bs es low z dst top H) := by
  apply atIntro
  intro β j Δ src keep input within
  let lo := low.relabel j
  let goal := boundedPositive raw L (c.relabel j) (t.relabel j) src (dst.relabel j) (suc z) (H.relabel j)
  rw [zRelabel]
  change D B Δ goal
  have same : D B Δ (eqn (add lo (suc z)) (suc lo)) :=
    ⟨ID1Completion.InternalTagArithmeticSupportProof.trans (addSucc lo z) (congSuc (addZero lo))⟩
  have first := moveStamp observer (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
    (bs.relabel j) (es.relabel j) (add lo (suc z)) (suc lo) src same
    (by simpa only [lo,zRelabel] using input)
  have last := renameInto endLeast j Δ keep
  rw [stampRename] at last
  have allowed : D B Δ (ltF (suc lo) (suc (top.relabel j))) := by
    obtain ⟨eq⟩ := same
    obtain ⟨lt⟩ := (show D B Δ (ltF (add lo (suc z)) (suc (top.relabel j))) from
      by simpa only [lo,zRelabel] using within)
    exact ⟨orderLeft _ eq lt⟩
  apply one β j Δ lo src (dst.relabel j) goal keep first last allowed
  intro γ k Ω q w r _ calls headBound
  change D B Ω ((boundedPositive raw L (c.relabel j) (t.relabel j) src
    (dst.relabel j) (suc z) (H.relabel j)).relabel k)
  simp only [boundedRename,sucRelabel,zRelabel]
  let cc := (c.relabel j).relabel k
  let tt := (t.relabel j).relabel k
  let ss := src.relabel k
  let dd := (dst.relabel j).relabel k
  let HH := (H.relabel j).relabel k
  let hop := hopCodeTerm dd q w r
  let cert := singletonCertificate dd q w r
  let bound := rawCons HH z
  have positive := fromCalls raw L cc tt ss dd q w r calls
  have scan := exact_OpenStatRepeatStep B γ Ω z HH z (exact_OpenStatRepeatZero B γ Ω HH)
  have nilBound : D B Ω (ltF z (suc z)) := ⟨equalToNext (refl z)⟩
  have below := exact_OpenSparseConsWeak B γ Ω hop HH z z headBound nilBound
  exact boundedIntro raw L cc tt ss dd (suc z) HH cert bound (andI positive (andI scan below))

set_option maxHeartbeats 1300000 in
theorem succRow (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low dst top H : OTerm α)
    (choose : StampLeastInScope B Γ observer c t f u bs es)
    (one : BoundedLowerOneInScope B Γ observer raw L c t f u bs es top H) :
    D B (motive observer raw L c t f u bs es low dst top H :: Γ.map weaken)
      (successorInstance (motive observer raw L c t f u bs es low dst top H)) := by
  let j : α → α ⊕ Fin 1 := Sum.inl
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let P := motive observer raw L c t f u bs es low dst top H
  let Δ := P :: Γ.map weaken
  have here (g : Formula α) (hg : g ∈ Γ) : g.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
  rw [motiveNext]
  apply atIntro
  intro β k Ω src keep input within
  let ren := k ∘ j
  let scope := keepTwo here keep
  let cc := c.relabel ren
  let tt := t.relabel ren
  let ff := f.relabel ren
  let uu := u.relabel ren
  let bs' := bs.relabel ren
  let es' := es.relabel ren
  let lo := low.relabel ren
  let nn := n.relabel k
  let dd := dst.relabel ren
  let hi := top.relabel ren
  let HH := H.relabel ren
  let prev := add lo (suc nn)
  let goal := boundedPositive raw L cc tt src dd (suc (suc nn)) HH
  simp only [sucRelabel,Term.relabel_relabel]
  change D B Ω goal
  have old : D B Δ (boundedAt observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
      (bs.relabel j) (es.relabel j) (low.relabel j) n (dst.relabel j) (top.relabel j) (H.relabel j)) :=
    (show D B Δ P from hyp)
  have old' : D B Ω (boundedAt observer raw L cc tt ff uu bs' es' lo nn dd hi HH) := by
    have got := renameInto old k Ω keep
    rw [atRename] at got
    simpa only [ren,cc,tt,ff,uu,bs',es',lo,nn,dd,hi,HH,Term.relabel_relabel] using got
  have eq : D B Ω (eqn (add lo (suc (suc nn))) (suc prev)) := ⟨addSucc lo (suc nn)⟩
  have highAllowed : D B Ω (ltF (suc prev) (suc hi)) := by
    obtain ⟨e⟩ := eq
    obtain ⟨lt⟩ := (show D B Ω (ltF (add lo (suc (suc nn))) (suc hi)) from
      by simpa only [lo,nn,hi,ren,Term.relabel_relabel,sucRelabel] using within)
    exact ⟨orderLeft _ e lt⟩
  have lowAllowed : D B Ω (ltF prev (suc hi)) :=
    rightSuccessor prev hi (strictWeakTrans prev (suc prev) hi ⟨equalToNext (refl prev)⟩ highAllowed)
  have start : D B Ω (stampLeast observer cc tt ff uu bs' es' (suc prev) src) := by
    exact moveStamp observer cc tt ff uu bs' es' _ _ src eq
      (by simpa only [ren,cc,tt,ff,uu,bs',es',lo,nn,addRelabel,sucRelabel,Term.relabel_relabel] using input)
  apply choose β ren Ω prev goal scope
  intro γ m Ξ mid stay least
  change D B Ξ ((boundedPositive raw L cc tt src dd (suc (suc nn)) HH).relabel m)
  simp only [boundedRename,sucRelabel]
  have previous := renameInto old' m Ξ stay
  rw [atRename] at previous
  have tailPath := atUse observer raw L (cc.relabel m) (tt.relabel m) (ff.relabel m) (uu.relabel m)
    (bs'.relabel m) (es'.relabel m) (lo.relabel m) (nn.relabel m) mid (dd.relabel m) (hi.relabel m) (HH.relabel m)
    previous (by simpa only [prev,addRelabel,sucRelabel] using least)
    (by simpa only [orderRename,prev,addRelabel,sucRelabel] using renameInto lowAllowed m Ξ stay)
  let nextGoal := boundedPositive raw L (cc.relabel m) (tt.relabel m) (src.relabel m) (dd.relabel m)
    (suc (suc (nn.relabel m))) (HH.relabel m)
  change D B Ξ nextGoal
  apply boundedCases raw L (cc.relabel m) (tt.relabel m) mid (dd.relabel m)
    (suc (nn.relabel m)) (HH.relabel m) nextGoal tailPath
  intro δ l Ψ cert bound retain data
  change D B Ψ ((boundedPositive raw L (cc.relabel m) (tt.relabel m) (src.relabel m) (dd.relabel m)
    (suc (suc (nn.relabel m))) (HH.relabel m)).relabel l)
  simp only [boundedRename,sucRelabel]
  let join := l ∘ m
  let full := join ∘ ren
  let next := prev.relabel join
  let x := src.relabel join
  let y := mid.relabel l
  let C := c.relabel full
  let T := t.relabel full
  let Dst := dst.relabel full
  let Head := H.relabel full
  let N := nn.relabel join
  let lastGoal := boundedPositive raw L C T x Dst (suc (suc N)) Head
  suffices result : D B Ψ lastGoal by
    simpa only [lastGoal,C,T,x,Dst,Head,N,full,join,ren,cc,tt,dd,HH,Term.relabel_relabel,
      Function.comp_assoc] using result
  have source := renameInto start join Ψ (keepTwo stay retain)
  rw [stampRename,sucRelabel] at source
  have middle := renameInto least l Ψ retain
  rw [stampRename] at middle
  apply one δ full Ψ next x y lastGoal (keepTwo scope (keepTwo stay retain))
  · simpa only [full,cc,tt,ff,uu,bs',es',join,next,x,Term.relabel_relabel,Function.comp_assoc] using source
  · simpa only [full,join,next,y,Term.relabel_relabel,Function.comp_assoc] using middle
  · simpa only [orderRename,sucRelabel,hi,full,next,Term.relabel_relabel,Function.comp_assoc]
      using renameInto highAllowed join Ψ (keepTwo stay retain)
  intro ε rj Λ q w r save calls headBound
  change D B Λ ((boundedPositive raw L C T x Dst (suc (suc N)) Head).relabel rj)
  simp only [boundedRename,sucRelabel]
  let C' := C.relabel rj
  let T' := T.relabel rj
  let X' := x.relabel rj
  let Y' := y.relabel rj
  let Z' := Dst.relabel rj
  let H' := Head.relabel rj
  let N' := N.relabel rj
  let hop := hopCodeTerm Y' q w r
  have tail := renameInto (andL data) rj Λ save
  rw [positiveRename] at tail
  have scanTail := renameInto (andL (andR data)) rj Λ save
  simp only [programRename,binaryInputsRename,sucRelabel] at scanTail
  have boundTail := renameInto (andR (andR data)) rj Λ save
  rw [orderRename,sucRelabel] at boundTail
  have kept : D B Λ (positiveAt raw L C' T' Y' (cert.relabel rj) Z') := by
    simpa only [C',T',Y',Z',C,T,y,Dst,full,join,cc,tt,dd,Term.relabel_relabel,Function.comp_assoc] using tail
  have read : D B Λ (programGraph statRepeat (bound.relabel rj) ![suc N',H']) := by
    simpa only [N',H',N,Head,HH,full,join,Term.relabel_relabel,Function.comp_assoc] using scanTail
  have path := exact_OpenStatPositivePrependLiteral raw L B ε Λ C' T' X' Y' Z' q w r (cert.relabel rj) calls kept
  have scan := exact_OpenStatRepeatStep B ε Λ (suc N') H' (bound.relabel rj) read
  have below := exact_OpenSparseConsWeak B ε Λ hop H' (cert.relabel rj) (bound.relabel rj) headBound boundTail
  exact boundedIntro raw L C' T' X' Z' (suc (suc N')) H' _ _ (andI path (andI scan below))

#print axioms baseRow
#print axioms succRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedRowsProofV2
