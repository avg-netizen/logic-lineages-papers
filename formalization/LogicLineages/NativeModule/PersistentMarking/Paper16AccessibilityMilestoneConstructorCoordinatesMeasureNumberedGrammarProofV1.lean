module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedMeasureCombineOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarNumberedOwnBoundsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthObservationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverMeasuredDispatchRenameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureObservedSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `b1552b5adbec50fc1bf975b1ff5fa77dfc08108ea64d7c3ecbeacd3cdd09c34b`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumberedGrammarProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalChosenAuxMeasureCombine (maximum)
open NumberedWindowInternalChosenAuxMeasureObservedSyntaxProof (pairRename)
open NumberedWindowInternalCoverMeasuredDispatchRenameProof (keepThrough)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNumberedMeasureCombineTargets (numberedJoin NumberedJoinBounds)
open NumberedWindowInternalCoverNumberedMeasureCombineOpenProof (exact_OpenCoverNumberedJoin)
open NumberedWindowInternalCoverSelectedGrammarNumberedOwnTargets (BoundedNumberedArgs)
open NumberedWindowInternalCoverSelectedGrammarNumberedOwnBoundsProof
  (exact_OpenSelectedGrammarNumberedAtBounds)
open NumberedWindowInternalCoverSelectedGrammarWidthObservationProof (observationCases)
open NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof (observedRename)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1 (measuredArgsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1 (exact_OpenNumberedMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem joinBoundsRename {β : Type} (p k dl dr wl wr w : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (good : NumberedJoinBounds B Γ p k dl dr wl wr w) :
    NumberedJoinBounds B Δ (p.relabel j) (k.relabel j) (dl.relabel j) (dr.relabel j)
      (wl.relabel j) (wr.relabel j) (w.relabel j) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [pairRename,sucRelabel,addRelabel] using renameInto good.parent j Δ keep
  · simpa only [orderRename,sucRelabel,addRelabel] using renameInto good.leftDepth j Δ keep
  · simpa only [orderRename,sucRelabel,addRelabel] using renameInto good.rightDepth j Δ keep
  · simpa only [orderRename,sucRelabel] using renameInto good.leftWidth j Δ keep
  · simpa only [orderRename,sucRelabel] using renameInto good.rightWidth j Δ keep
  · simpa only [orderRename,sucRelabel] using renameInto good.storedNumeral j Δ keep

private theorem atNumberedWidth (F : Program 1) (s : Settings)
    (h ty label l r ml dl wl ls lt la mr dr wr rs rt ra p w : OTerm α) (goal : Formula α)
    (head : D B Γ (memberGraph (headsTerm s α) h))
    (type : D B Γ (memberGraph (typesTerm s α) ty))
    (left : MeasuredArgs F s B Γ l ml dl wl ls lt la)
    (right : MeasuredArgs F s B Γ r mr dr wr rs rt ra)
    (measure : D B Γ (unary (actualTermMeasure F) p (numberedTerm h ty label l r)))
    (bound : NumberedJoinBounds B Γ p label dl dr wl wr w)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ
        (numberedTerm (h.relabel j) (ty.relabel j) (label.relabel j) (l.relabel j) (r.relabel j))
        (p.relabel j) (suc (add (dl.relabel j) (dr.relabel j))) (w.relabel j) state terms args →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply observationCases (add dl dr) (headsTerm s α) (typesTerm s α) w goal
  intro β j Δ before prevTerms prevArgs keep prior
  apply observationCases (suc (add (dl.relabel j) (dr.relabel j))) (headsTerm s β) (typesTerm s β)
    (w.relabel j) (goal.relabel j)
  intro γ k Ξ state terms args retain next
  let map := k ∘ j
  have scope := keepThrough j k keep retain
  let H := headsTerm s γ
  let K := typesTerm s γ
  let N := add (dl.relabel map) (dr.relabel map)
  let W := w.relabel map
  let L := l.relabel map
  let R := r.relabel map
  have b := joinBoundsRename p label dl dr wl wr w map Ξ scope bound
  have l' := measuredArgsRename F s l ml dl wl ls lt la map Ξ scope left
  have r' := measuredArgsRename F s r mr dr wr rs rt ra map Ξ scope right
  have earlierL : BoundedNumberedArgs B Ξ N H K W (dl.relabel map) (wl.relabel map)
      (ls.relabel map) (lt.relabel map) (la.relabel map) L :=
    ⟨l'.grammar.scope,l'.grammar.hit,b.leftDepth,b.leftWidth⟩
  have earlierR : BoundedNumberedArgs B Ξ N H K W (dr.relabel map) (wr.relabel map)
      (rs.relabel map) (rt.relabel map) (ra.relabel map) R :=
    ⟨r'.grammar.scope,r'.grammar.hit,b.rightDepth,b.rightWidth⟩
  have head' := renameInto head map Ξ scope
  simp only [graphRename,headsTerm,numeralRename] at head'
  have type' := renameInto type map Ξ scope
  simp only [graphRename,typesTerm,numeralRename] at type'
  have previous := renameInto prior k Ξ retain
  simp only [observedRename,headsTerm,typesTerm,numeralRename,addRelabel,Term.relabel_relabel] at previous
  simp only [sucRelabel,addRelabel,headsTerm,typesTerm,numeralRename,Term.relabel_relabel] at next
  have hit := exact_OpenSelectedGrammarNumberedAtBounds B γ Ξ N H K W
    (dl.relabel map) (wl.relabel map) (ls.relabel map) (lt.relabel map) (la.relabel map)
    (dr.relabel map) (wr.relabel map) (rs.relabel map) (rt.relabel map) (ra.relabel map)
    (before.relabel k) (prevTerms.relabel k) (prevArgs.relabel k)
    state terms args (h.relabel map) (ty.relabel map) (label.relabel map) L R
    earlierL earlierR previous next head' type' b.storedNumeral
  have m := moveReport map Ξ scope _ p (numberedTerm h ty label l r) measure
  rw [numberedRename] at m
  rw [formulaRelabelComposition j k goal]
  exact use γ map Ξ state terms args scope ⟨m,b.parent,⟨next,hit⟩⟩

private theorem atJoinReport (F : Program 1) (s : Settings)
    (h ty label l r ml dl wl ls lt la mr dr wr rs rt ra p : OTerm α) (goal : Formula α)
    (head : D B Γ (memberGraph (headsTerm s α) h))
    (type : D B Γ (memberGraph (typesTerm s α) ty))
    (left : MeasuredArgs F s B Γ l ml dl wl ls lt la)
    (right : MeasuredArgs F s B Γ r mr dr wr rs rt ra)
    (join : D B Γ (programGraph numberedJoin p ![label,ml,mr]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ
        (numberedTerm (h.relabel j) (ty.relabel j) (label.relabel j) (l.relabel j) (r.relabel j))
        (p.relabel j) (suc (add (dl.relabel j) (dr.relabel j))) w state terms args →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCases maximum ![wl,wr] goal
  intro β j Δ mid keep low
  rw [binaryInputsRename] at low
  apply programCases maximum ![label.relabel j,mid] (goal.relabel j)
  intro γ k Ξ w retain high
  rw [binaryInputsRename] at high
  let map := k ∘ j
  have total := keepThrough j k keep retain
  have h' := renameInto head map Ξ total
  simp only [graphRename,headsTerm,numeralRename] at h'
  have type' := renameInto type map Ξ total
  simp only [graphRename,typesTerm,numeralRename] at type'
  have l' := measuredArgsRename F s l ml dl wl ls lt la map Ξ total left
  have r' := measuredArgsRename F s r mr dr wr rs rt ra map Ξ total right
  have join' := renameInto join map Ξ total
  rw [programRename, tripleInputsRename] at join'
  have mid' := renameInto low k Ξ retain
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at mid'
  simp only [Term.relabel_relabel] at high
  have bounds := exact_OpenCoverNumberedJoin B γ Ξ (p.relabel map) (label.relabel map)
    (ml.relabel map) (mr.relabel map) (dl.relabel map) (dr.relabel map)
    (wl.relabel map) (wr.relabel map) (mid.relabel k) w l'.pair r'.pair mid' high join'
  have measured := exact_OpenNumberedMeasure F B γ Ξ (h.relabel map) (ty.relabel map) (label.relabel map)
    (l.relabel map) (r.relabel map) (ml.relabel map) (mr.relabel map) (p.relabel map)
    l'.measure r'.measure join'
  apply atNumberedWidth F s (h.relabel map) (ty.relabel map) (label.relabel map)
    (l.relabel map) (r.relabel map) (ml.relabel map) (dl.relabel map) (wl.relabel map)
    (ls.relabel map) (lt.relabel map) (la.relabel map) (mr.relabel map) (dr.relabel map)
    (wr.relabel map) (rs.relabel map) (rt.relabel map) (ra.relabel map)
    (p.relabel map) w ((goal.relabel j).relabel k) h' type' l' r' measured bounds
  intro δ g Ω state terms args take completed
  have scope := keepThrough map g total take
  simp only [Term.relabel_relabel] at completed
  rw [formulaRelabelComposition j k goal,formulaRelabelComposition map g goal]
  exact use δ (g ∘ map) Ω (w.relabel g) state terms args scope completed

set_option maxHeartbeats 1000000 in
theorem exact_OpenNumberedGrammar : OpenNumberedGrammar := by
  intro F s B α Γ h ty label l r ml dl wl ls lt la mr dr wr rs rt ra goal head type left right use
  apply programCases numberedJoin ![label,ml,mr] goal
  intro β j Δ p keep report
  rw [tripleInputsRename] at report
  have head' := renameInto head j Δ keep
  simp only [graphRename,headsTerm,numeralRename] at head'
  have type' := renameInto type j Δ keep
  simp only [graphRename,typesTerm,numeralRename] at type'
  apply atJoinReport F s (h.relabel j) (ty.relabel j) (label.relabel j) (l.relabel j) (r.relabel j)
    (ml.relabel j) (dl.relabel j) (wl.relabel j) (ls.relabel j) (lt.relabel j) (la.relabel j)
    (mr.relabel j) (dr.relabel j) (wr.relabel j) (rs.relabel j) (rt.relabel j) (ra.relabel j)
    p (goal.relabel j) head' type'
    (measuredArgsRename F s l ml dl wl ls lt la j Δ keep left)
    (measuredArgsRename F s r mr dr wr rs rt ra j Δ keep right) report
  intro γ k Ξ w state terms args retain completed
  simp only [Term.relabel_relabel] at completed
  rw [formulaRelabelComposition j k goal]
  exact use γ (k ∘ j) Ξ (p.relabel k)
    (suc (add (dl.relabel (k ∘ j)) (dr.relabel (k ∘ j)))) w state terms args
    (keepThrough j k keep retain) completed

#print axioms exact_OpenNumberedGrammar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumberedGrammarProofV1
