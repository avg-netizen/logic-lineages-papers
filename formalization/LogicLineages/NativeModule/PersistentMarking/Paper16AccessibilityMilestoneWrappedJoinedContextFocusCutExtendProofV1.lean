module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsAgreementProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutExtendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof (binaryCases)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountConsAgreementProof (exact_LiteralConsCongruence)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverTransitivity)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedScratchSwapProofV1 (exact_ScratchPermutationFromAdjacentCons)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveCons {β : Type} (x h t : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (cons : D B Γ (consGraph x h t)) :
    D B Δ (consGraph (x.relabel j) (h.relabel j) (t.relabel j)) := by
  simpa only [consGraphRename] using renameInto cons j Δ keep

private theorem movePermutation {β : Type} (x y : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (seen : D B Γ (programGraph permutation (suc z) ![x,y])) :
    D B Δ (programGraph permutation (suc z) ![x.relabel j,y.relabel j]) := by
  simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto seen j Δ keep

private theorem moveOneFront (head selected whole oldTail rest cut newRest : OTerm α)
    (goal : Formula α)
    (outer : D B Γ (consGraph whole head oldTail))
    (picked : D B Γ (consGraph cut selected rest))
    (tailPerm : D B Γ (programGraph permutation (suc z) ![oldTail,cut]))
    (nextRest : D B Γ (consGraph newRest head rest))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph out (selected.relabel j) (newRest.relabel j)) →
      D B Δ (programGraph permutation (suc z) ![whole.relabel j,out]) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply binaryCases consCode head cut goal
  intro β j Δ mid keep front
  have congruence := exact_LiteralConsCongruence (head.relabel j) (oldTail.relabel j) (cut.relabel j)
    (whole.relabel j) mid (moveCons whole head oldTail j Δ keep outer) front
    (movePermutation oldTail cut j Δ keep tailPerm)
  apply binaryCases consCode (selected.relabel j) (newRest.relabel j) (goal.relabel j)
  intro γ k Ω out stay chosen
  let n := k ∘ j
  have all := keepThrough j k keep stay
  have swapped := exact_ScratchPermutationFromAdjacentCons B γ Ω
    (head.relabel n) (selected.relabel n) (rest.relabel n) (newRest.relabel n) (cut.relabel n)
    (mid.relabel k) out (moveCons newRest head rest n Ω all nextRest)
    (moveCons cut selected rest n Ω all picked)
    (by simpa only [n,Term.relabel_relabel] using moveCons mid (head.relabel j) (cut.relabel j) k Ω stay front)
    (by simpa only [n,Term.relabel_relabel] using chosen)
  have stable := movePermutation (whole.relabel j) mid k Ω stay congruence
  have final := exact_LiteralObserverTransitivity (whole.relabel n) (mid.relabel k) out
    (by simpa only [n,Term.relabel_relabel] using stable) swapped
  rw [formulaRelabelComposition]
  exact use γ n Ω out all (by simpa only [n,Term.relabel_relabel] using chosen) final

theorem exact_OpenExtendContextFocusCut : OpenExtendContextFocusCut := by
  intro B α Γ head a b left right leftTail rightTail lCons rCons held
  let goal := FocusScratchCut a b left right
  apply focusCutCases a b leftTail rightTail goal held
  intro β j Δ rest lc rc keep proof
  obtain ⟨data⟩ := proof
  let h := head.relabel j
  let x := a.relabel j
  let y := b.relabel j
  let l := left.relabel j
  let r := right.relabel j
  let lt := leftTail.relabel j
  let rt := rightTail.relabel j
  have atLeft : D B Δ (consGraph l h lt) := moveCons left head leftTail j Δ keep lCons
  have atRight : D B Δ (consGraph r h rt) := moveCons right head rightTail j Δ keep rCons
  have leftPicked : D B Δ (consGraph lc x rest) := ⟨Derivation.conjunctionLeft data⟩
  have rightPicked : D B Δ (consGraph rc y rest) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩
  have leftPerm : D B Δ (programGraph permutation (suc z) ![lt,lc]) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight data))⟩
  have rightPerm : D B Δ (programGraph permutation (suc z) ![rt,rc]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight data))⟩
  change D B Δ ((FocusScratchCut a b left right).relabel j)
  rw [focusScratchCutRename]
  change D B Δ (FocusScratchCut x y l r)
  apply binaryCases consCode h rest (FocusScratchCut x y l r)
  intro γ k Ω grown stay grownCons
  rw [focusScratchCutRename]
  apply moveOneFront (h.relabel k) (x.relabel k) (l.relabel k) (lt.relabel k)
    (rest.relabel k) (lc.relabel k) grown _
    (moveCons l h lt k Ω stay atLeft) (moveCons lc x rest k Ω stay leftPicked)
    (movePermutation lt lc k Ω stay leftPerm) grownCons
  intro δ m Ξ newLeft keepLeft newLeftCons newLeftPerm
  rw [focusScratchCutRename]
  have rightOuter := moveCons (r.relabel k) (h.relabel k) (rt.relabel k) m Ξ keepLeft
    (moveCons r h rt k Ω stay atRight)
  have rightOne := moveCons (rc.relabel k) (y.relabel k) (rest.relabel k) m Ξ keepLeft
    (moveCons rc y rest k Ω stay rightPicked)
  have rightPrevious := movePermutation (rt.relabel k) (rc.relabel k) m Ξ keepLeft
    (movePermutation rt rc k Ω stay rightPerm)
  have remaining := moveCons grown (h.relabel k) (rest.relabel k) m Ξ keepLeft grownCons
  apply moveOneFront _ _ _ _ _ _ (grown.relabel m) _ rightOuter rightOne rightPrevious remaining
  intro ε n Θ newRight keepRight newRightCons newRightPerm
  rw [focusScratchCutRename]
  have aCons := moveCons newLeft ((x.relabel k).relabel m) (grown.relabel m) n Θ keepRight newLeftCons
  have aPerm := movePermutation ((l.relabel k).relabel m) newLeft n Θ keepRight newLeftPerm
  obtain ⟨aCons⟩ := aCons
  obtain ⟨bCons⟩ := newRightCons
  obtain ⟨aPerm⟩ := aPerm
  obtain ⟨bPerm⟩ := newRightPerm
  exact focusCutIntro _ _ _ _ _ (newLeft.relabel n) newRight
    ⟨Derivation.conjunctionIntroduction aCons (Derivation.conjunctionIntroduction bCons
      (Derivation.conjunctionIntroduction aPerm bPerm))⟩

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutExtendProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutExtendProofV1.exact_OpenExtendContextFocusCut
