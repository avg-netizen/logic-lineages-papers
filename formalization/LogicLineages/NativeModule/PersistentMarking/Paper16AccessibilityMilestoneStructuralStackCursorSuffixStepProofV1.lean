module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! An actual pop retains the original checked suffix and the same destination.
Frozen target SHA-256 `0ec205532218f93eb66092c148ee5afb1e29a98a9ca21f3318097575b609a5f8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique successorValue programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph consEquation)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1 (exact_CheckedFrameParserCases)
open Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1 (exact_CheckedFramePackedHeadCases)
open Paper16AccessibilityMilestoneStructuralStackFrameListProofV1 (exact_ParsedFrameListCases)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
  (exact_CursorSuffixIntro exact_CursorSuffixCases exact_CursorSuffixRename)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameRename {β : Type} (j : α → β) (src dst rest : OTerm α) :
    (frameTerm src dst rest).relabel j =
      frameTerm (src.relabel j) (dst.relabel j) (rest.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem consCongr (a b c d : OTerm α)
    (head : Nonempty (Derivation B Γ (eqn a c))) (tail : Nonempty (Derivation B Γ (eqn b d))) :
    Nonempty (Derivation B Γ (eqn (rawCons a b) (rawCons c d))) := by
  have moved := inputsTransport fieldCons (rawCons a b) ![a,b] ![c,d]
    (fun i => Fin.cases head (Fin.cases tail (fun j => Fin.elim0 j)) i) (consGraph a b)
  simpa only [rawCons] using consEquation (rawCons a b) c d moved

private theorem moveRest (scalar : Program 1) (src dst a b : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn a b)))
    (held : G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst a]) :
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst b] := by
  have inner := consCongr a z b z same ⟨refl z⟩
  have middle := consCongr dst _ dst _ ⟨refl dst⟩ inner
  have outer : Nonempty (Derivation B Γ (eqn (frameTerm src dst a) (frameTerm src dst b))) :=
    consCongr src _ src _ ⟨refl src⟩ middle
  exact headTransport (checkedFrame scalar) (suc z) (frameTerm src dst a) (frameTerm src dst b)
    (fun i => Fin.elim0 i) outer held

private theorem moveStep (next a b extra : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn a b)))
    (held : G B Γ cursorStep next ![rawCons a extra]) :
    G B Γ cursorStep next ![rawCons b extra] :=
  headTransport cursorStep next (rawCons a extra) (rawCons b extra) (fun i => Fin.elim0 i)
    (consCongr a extra b extra same ⟨refl extra⟩) held

private theorem cursorEmpty (extra : OTerm α) :
    G B Γ cursorStep (rawCons z (suc extra)) ![rawCons z extra] := by
  let state := rawCons z extra
  obtain ⟨view⟩ := canonicalCell (body := B) (Γ := Γ) z extra
  have head : Nonempty (Derivation B Γ (unary cellHead z state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight view)⟩
  have tail : Nonempty (Derivation B Γ (unary cellTail extra state)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight view)⟩
  have count := makeUnary .succ cellTail (suc extra) state extra (successorValue ![extra]) tail
  exact zeroBranchIntro cellHead (consOf (constantZero 1) (applyUnary .succ cellTail))
    (consOf (applyUnary cellTail cellHead) cellTail) (rawCons z (suc extra)) ![state] head
    (consOfGraph (constantZero 1) (applyUnary .succ cellTail) z (suc extra) ![state]
      (constantZeroValue ![state]) count)

private theorem cursorCons (entry tail extra : OTerm α) :
    G B Γ cursorStep (rawCons tail extra) ![rawCons (rawCons entry tail) extra] := by
  let rest := rawCons entry tail
  let state := rawCons rest extra
  obtain ⟨view⟩ := canonicalCell (body := B) (Γ := Γ) rest extra
  obtain ⟨head⟩ := canonicalCell (body := B) (Γ := Γ) entry tail
  have restRead : Nonempty (Derivation B Γ (unary cellHead rest state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight view)⟩
  have offset : Nonempty (Derivation B Γ (unary cellTail extra state)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight view)⟩
  have pop := makeUnary cellTail cellHead tail state rest
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight head)⟩ restRead
  exact successorBranchIntro cellHead (consOf (constantZero 1) (applyUnary .succ cellTail))
    (consOf (applyUnary cellTail cellHead) cellTail) (rawCons tail extra) _ ![state] restRead
    (consOfGraph (applyUnary cellTail cellHead) cellTail tail extra ![state] pop offset)

private theorem advanceParsed (scalar : Program 1) (src dst rest extra code out : OTerm α)
    (parsed : G B Γ parser (suc code) ![rest])
    (held : G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst rest])
    (step : G B Γ cursorStep out ![rawCons rest extra]) :
    Nonempty (Derivation B Γ (cursorSuffix scalar dst out)) := by
  let goal := cursorSuffix scalar dst out
  apply exact_ParsedFrameListCases B α Γ rest code goal parsed
  · let P := eqn rest z
    have nil : Nonempty (Derivation B (P :: Γ) P) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have accepted := moveRest scalar src dst rest z nil (held.map (fun proof => addHyp proof P))
    have ran := moveStep out rest z extra nil (step.map (fun proof => addHyp proof P))
    have computed := valueUnique cursorStep out (rawCons z (suc extra)) ![rawCons z extra]
      ran (cursorEmpty extra)
    exact exact_CursorSuffixIntro scalar B α (P :: Γ) dst out src z (suc extra) computed accepted
  · intro β j Δ entry tail keep shell
    let source := src.relabel j
    let dest := dst.relabel j
    let offset := extra.relabel j
    let answer := out.relabel j
    let remaining := rest.relabel j
    let literal := rawCons entry tail
    have selected := renameInto held j Δ keep
    simp only [programRename,oneRename,sucRelabel,zRelabel,frameRename] at selected
    have heldStep := renameInto step j Δ keep
    simp only [programRename,oneRename,rawConsRename] at heldStep
    have accepted := moveRest scalar source dest remaining literal shell selected
    have ran := moveStep answer remaining literal offset shell heldStep
    have computed : Nonempty (Derivation B Δ (eqn answer (rawCons tail offset))) :=
      valueUnique cursorStep answer (rawCons tail offset) ![rawCons literal offset] ran
        (cursorCons entry tail offset)
    change Nonempty (Derivation B Δ ((cursorSuffix scalar dst out).relabel j))
    rw [exact_CursorSuffixRename]
    apply exact_CheckedFramePackedHeadCases scalar B β Δ source dest entry tail
      (cursorSuffix scalar dest answer) accepted
    intro γ k omega ty arg prior stay _ _ clipped _ _
    have same := renameInto computed k omega stay
    simp only [eqnRelabel,rawConsRename] at same
    rw [exact_CursorSuffixRename]
    exact exact_CursorSuffixIntro scalar B γ omega (dest.relabel k) (answer.relabel k)
      prior (tail.relabel k) (offset.relabel k) same clipped

theorem exact_CursorStepSuffix : CursorStepSuffix := by
  intro scalar B α Γ dst current out held step
  apply exact_CursorSuffixCases scalar B α Γ dst current (cursorSuffix scalar dst out) held
  intro β j Δ src rest extra keep shell checked
  have ran := renameInto step j Δ keep
  simp only [programRename,oneRename] at ran
  have actual : G B Δ cursorStep (out.relabel j) ![rawCons rest extra] := by
    have inputs : Fin.cons (rawCons rest extra) (fun i => Fin.elim0 i) =
        (![rawCons rest extra] : Fin 1 → OTerm β) := by
      funext i
      obtain rfl := Fin.eq_zero i
      rfl
    rw [← inputs]
    exact headTransport cursorStep (out.relabel j) (current.relabel j) (rawCons rest extra)
      (fun i => Fin.elim0 i) shell ran
  rw [exact_CursorSuffixRename]
  apply exact_CheckedFrameParserCases scalar B β Δ src (dst.relabel j) rest _ checked
  intro γ k omega code stay parsed _
  rw [exact_CursorSuffixRename]
  have accepted := renameInto checked k omega stay
  simp only [programRename,oneRename,sucRelabel,zRelabel,frameRename] at accepted
  have moved := renameInto actual k omega stay
  simp only [programRename,oneRename,rawConsRename] at moved
  exact advanceParsed scalar (src.relabel k) ((dst.relabel j).relabel k)
    (rest.relabel k) (extra.relabel k) code ((out.relabel j).relabel k) parsed accepted moved

#print axioms exact_CursorStepSuffix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixStepProofV1
