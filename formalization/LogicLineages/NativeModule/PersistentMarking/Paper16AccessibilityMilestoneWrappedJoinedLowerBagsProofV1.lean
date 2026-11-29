module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerBagsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (baseSlots extraSlots scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1 (exact_OpenConstructorSlotValues)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneWrappedJoinedLowerAssembleTargetsV1 (SharedLowerBags)
open Paper16AccessibilityMilestoneWrappedJoinedLowerBagsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1 (exact_SharedConstructorBagReports)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (stay : ∀ p ∈ Δ, p.relabel k ∈ Θ) : ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Θ := by
  intro p hp
  simpa only [formulaRelabelComposition] using stay _ (keep p hp)

private theorem addressTermRename {β : Type} (ctx ty raw : OTerm α) (j : α → β) :
    (addressTerm ctx ty raw).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (raw.relabel j) := by
  simp only [addressTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

private theorem moveSlot {β : Type} (read : Program 1) (ctx ty raw slot : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : D B Γ (unary read slot (addressTerm ctx ty raw))) :
    D B Δ (unary read (slot.relabel j) (addressTerm (ctx.relabel j) (ty.relabel j) (raw.relabel j))) := by
  simpa only [addressTermRename] using moveReport j Δ keep read slot (addressTerm ctx ty raw) held

private theorem moveLeast {β : Type} (L : Program 3) (ctx ty raw value : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : D B Γ (programGraph L (suc value) ![ctx,ty,raw])) :
    D B Δ (programGraph L (suc (value.relabel j)) ![ctx.relabel j,ty.relabel j,raw.relabel j]) := by
  simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto held j Δ keep

private theorem selectedSlotPair (i : Program 1) (Q L : Program 3) (types : List Nat) (extras : Bool)
    (stability : SelectedConstructorScratchStable i Q L types)
    (ctx ty q r src dst slots : OTerm α) (goal : Formula α)
    (chooseX : D B Γ (programGraph L (suc src) ![ctx,ty,q]))
    (chooseY : D B Γ (programGraph L (suc dst) ![ctx,ty,r]))
    (headerX : D B Γ (unary (header 5 5) (suc z) q))
    (headerY : D B Γ (unary (header 5 5) (suc z) r))
    (slotX : D B Γ (unary (if extras then extraSlots else baseSlots) slots (addressTerm ctx ty q)))
    (slotY : D B Γ (unary (if extras then extraSlots else baseSlots) slots (addressTerm ctx ty r)))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch coord : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (scratchBag i (guardedChildLeast Q L) types extras) scratch
        (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j))) →
      D B Δ (unary (scratchBag i (guardedChildLeast Q L) types extras) scratch
        (addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j))) →
      D B Δ (unary (coordinateBag i (guardedChildLeast Q L) types extras) coord
        (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j))) →
      D B Δ (unary (coordinateBag i (guardedChildLeast Q L) types extras) coord
        (addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j))) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let x := addressTerm ctx ty q
  let y := addressTerm ctx ty r
  let G := guardedChildLeast Q L
  let scratchCode := scratchBag i G types extras
  apply exact_SharedConstructorBagReports i G types extras B α Γ x y ctx slots goal
    (literalAddress ctx ty q).2.1 (literalAddress ctx ty r).2.1 slotX slotY
  intro β j Δ scratch _ keep first second _ _
  simp only [x,y,addressTermRename] at first second
  have headX := renameInto headerX j Δ keep
  have headY := renameInto headerY j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at headX headY
  let c := ctx.relabel j
  let t := ty.relabel j
  have left := stability extras B β Δ c t (q.relabel j) (src.relabel j) scratch
    (.inr headX) (moveLeast L ctx ty q src j Δ keep chooseX) first
  have right := stability extras B β Δ c t (r.relabel j) (dst.relabel j) scratch
    (.inr headY) (moveLeast L ctx ty r dst j Δ keep chooseY) second
  have lx : D B Δ (unary scratchCode scratch (addressTerm c t (src.relabel j))) := left
  have ry : D B Δ (unary scratchCode scratch (addressTerm c t (dst.relabel j))) := right
  apply programCases repack ![scratch] (goal.relabel j)
  intro γ k Θ coord stay packed
  rw [inputsRename] at packed
  have sl := moveSlot scratchCode c t (src.relabel j) scratch k Θ stay lx
  have sr := moveSlot scratchCode c t (dst.relabel j) scratch k Θ stay ry
  have firstCoord := makeUnary repack scratchCode coord _ (scratch.relabel k) packed sl
  have secondCoord := makeUnary repack scratchCode coord _ (scratch.relabel k) packed sr
  have converted := next γ (k ∘ j) Θ (scratch.relabel k) coord (keepTwo keep stay)
    (by simpa only [c,t,scratchCode,G,Term.relabel_relabel] using sl)
    (by simpa only [c,t,scratchCode,G,Term.relabel_relabel] using sr)
    (by simpa only [c,t,coordinateBag,scratchCode,G,Term.relabel_relabel] using firstCoord)
    (by simpa only [c,t,coordinateBag,scratchCode,G,Term.relabel_relabel] using secondCoord)
  simpa only [formulaRelabelComposition] using converted

set_option maxHeartbeats 650000 in
theorem exact_OpenLowerCanonicalBagsFromScratchStable : OpenLowerCanonicalBagsFromScratchStable := by
  intro i Q L types stable B α Γ ctx ty q r src dst f t l bs es g t' l' bs' es' goal
    chooseX chooseY physical use
  let x := addressTerm ctx ty q
  let y := addressTerm ctx ty r
  have fieldsX := (exact_OpenConstructorSlotValues B α Γ x q (literalAddress ctx ty q).2.2.2).2
    f t l bs es physical.qPacked
  have fieldsY := (exact_OpenConstructorSlotValues B α Γ y r (literalAddress ctx ty r).2.2.2).2
    g t' l' bs' es' physical.rPacked
  have otherBase := outputTransport baseSlots bs' bs ![y] (physical.base.map symm) fieldsY.2.1
  have otherExtra := outputTransport extraSlots es' es ![y] (physical.extras.map symm) fieldsY.2.2
  apply selectedSlotPair i Q L types false stable ctx ty q r src dst bs goal chooseX chooseY
    fieldsX.1 fieldsY.1 fieldsX.2.1 otherBase
  intro β j Δ base coord keep bX bY cX cY
  let c := ctx.relabel j
  let t := ty.relabel j
  let q' := q.relabel j
  let r' := r.relabel j
  let u := src.relabel j
  let v := dst.relabel j
  have headX := renameInto fieldsX.1 j Δ keep
  have headY := renameInto fieldsY.1 j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at headX headY
  apply selectedSlotPair i Q L types true stable c t q' r' u v (es.relabel j) (goal.relabel j)
    (moveLeast L ctx ty q src j Δ keep chooseX) (moveLeast L ctx ty r dst j Δ keep chooseY)
    headX headY (moveSlot extraSlots ctx ty q es j Δ keep fieldsX.2.2)
    (moveSlot extraSlots ctx ty r es j Δ keep otherExtra)
  intro γ k Θ extra _ stay eX eY _ _
  let G := guardedChildLeast Q L
  have proof := use γ (k ∘ j) Θ (base.relabel k) extra (coord.relabel k) (keepTwo keep stay)
    { baseX := by simpa only [c,t,u,Term.relabel_relabel] using (moveSlot (scratchBag i G types false) c t u base k Θ stay bX)
      baseY := by simpa only [c,t,v,Term.relabel_relabel] using (moveSlot (scratchBag i G types false) c t v base k Θ stay bY)
      extraX := by simpa only [c,t,u,Term.relabel_relabel] using eX
      extraY := by simpa only [c,t,v,Term.relabel_relabel] using eY
      coordX := by simpa only [c,t,u,Term.relabel_relabel] using (moveSlot (coordinateBag i G types false) c t u coord k Θ stay cX)
      coordY := by simpa only [c,t,v,Term.relabel_relabel] using (moveSlot (coordinateBag i G types false) c t v coord k Θ stay cY) }
  simpa only [formulaRelabelComposition] using proof

#print axioms exact_OpenLowerCanonicalBagsFromScratchStable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerBagsProofV1
