module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1 (exact_OpenConstructorSlotValues)
open Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1 (exact_SharedConstructorBagReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem packedHead (tag : Nat) (ctx ty raw head : OTerm α)
    (rest : List (OTerm α)) (same : D B Γ (eqn raw (rawCons (numeral tag) (packedBody (head :: rest))))) :
    D B Γ (unary headCode head (addressTerm ctx ty raw)) := by
  let node := rawCons (numeral tag) (packedBody (head :: rest))
  have constant : D B Γ (unary (literal 1 tag) (numeral tag) node) := literalGraph tag ![node]
  have marked : D B Γ (unary (field 0) head node) :=
    (packedNode (literal 1 tag) (numeral tag) (head :: rest) constant).2.1
  exact makeUnary (field 0) rawLeast head (addressTerm ctx ty raw) raw
    (moveUnary (field 0) head node raw (same.map symm) marked)
    (literalAddress ctx ty raw).2.2.2

theorem exact_OpenContextPhysicalSlotReads : OpenContextPhysicalSlotReads := by
  intro B α Γ numbered extra ctx ty raw head written stamp fixedField moving active x shape
  have read := exact_OpenConstructorSlotValues B α Γ x raw (literalAddress ctx ty raw).2.2.2
  cases numbered with
  | false =>
    have reports := read.1 head moving shape
    exact ⟨reports.1,packedHead 4 ctx ty raw head [moving] shape,reports.2.1,reports.2.2⟩
  | true =>
    cases extra with
    | false =>
      have reports := read.2 head written stamp moving fixedField shape
      exact ⟨reports.1,packedHead 5 ctx ty raw head [written,stamp,moving,fixedField] shape,reports.2.1,reports.2.2⟩
    | true =>
      have reports := read.2 head written stamp fixedField moving shape
      exact ⟨reports.1,packedHead 5 ctx ty raw head [written,stamp,fixedField,moving] shape,reports.2.2,reports.2.1⟩

private theorem moveHeader {β : Type} (numbered : Bool) (raw : OTerm α) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : D B Γ (constructorHeaderOn numbered raw)) :
    D B Δ (unary (header 4 2) (suc z) (raw.relabel j)) ∨
      D B Δ (unary (header 5 5) (suc z) (raw.relabel j)) := by
  cases numbered
  · exact Or.inl (by simpa only [constructorHeaderOn,Bool.false_eq_true,if_false,unaryRename,sucRelabel,zRelabel]
      using renameInto held j Δ keep)
  · exact Or.inr (by simpa only [constructorHeaderOn,if_true,unaryRename,sucRelabel,zRelabel]
      using renameInto held j Δ keep)

theorem exact_OpenContextSelectedFixedScratch : OpenContextSelectedFixedScratch := by
  intro i Q L types numbered active stable B α Γ ctx ty q r a b otherSlots goal S read
    hq hr qa rb qSlots rSlots use
  let G := Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1.guardedChildLeast Q L
  let x := addressTerm ctx ty q
  let y := addressTerm ctx ty r
  have sameReader : (if !active then extraSlots else baseSlots) = read := by
    cases active <;> rfl
  apply exact_SharedConstructorBagReports i G types (!active) B α Γ x y ctx otherSlots goal
    (literalAddress ctx ty q).2.1 (literalAddress ctx ty r).2.1
    (by simpa only [x,sameReader] using qSlots) (by simpa only [y,sameReader] using rSlots)
  intro β j Δ scratch _ keep before after _ _
  have left := renameInto qa j Δ keep
  have right := renameInto rb j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at left right
  have src := stable (!active) B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (a.relabel j) scratch
    (moveHeader numbered q j Δ keep hq) left
    (by simpa only [x,addressRename,unary,G] using before)
  have dst := stable (!active) B β Δ (ctx.relabel j) (ty.relabel j) (r.relabel j) (b.relabel j) scratch
    (moveHeader numbered r j Δ keep hr) right
    (by simpa only [y,addressRename,unary,G] using after)
  exact use β j Δ scratch keep src dst

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadProofV1.exact_OpenContextPhysicalSlotReads
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadProofV1.exact_OpenContextSelectedFixedScratch
