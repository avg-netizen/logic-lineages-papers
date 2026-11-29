module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixMatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionSyntaxProof

/-! Cursor iteration preserves the original type of the index selected from the checked source context.
Frozen target SHA-256 `4197fe1b2a11d593366f14ef41c224f713c03154b90f6d3158fbf7b62dc8dff5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalNumericIteration (repeatGraph repeatProgram)
open ID1Completion.InternalNumericIterationSyntaxProof (repeatRename)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroRecover)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackCursorEmptyProofV1 (exact_EmptyCursorRepeat)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1 (exact_CheckedFrameParserCases)
open Paper16AccessibilityMilestoneStructuralStackFrameListProofV1 (exact_CheckedFrameNilSource exact_ParsedFrameListCases)
open Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1 (exact_CheckedFramePackedHeadCases)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalSlotNewest exact_LexicalSlotOlder)
open Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1 (exact_CursorRepeatAcrossPush)
open Paper16AccessibilityMilestoneStructuralStackPrefixMatchProofV1 (prefixConsCongr)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame typedFrameEntry)
open Paper16AccessibilityMilestoneStructuralStackCursorTypingScopeProofV1
  (D cursorTypingAtRename cursorTypingResultRename exact_CursorTypingAt exact_CursorTypingIntro
    exact_CursorTypingExhausted exact_CursorTypingMatched exact_CursorTypingInduction)
open Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveFrame (scalar : Program 1) (src dst old new : OTerm α)
    (equal : D B Γ (eqn old new))
    (checked : G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst old]) :
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst new] := by
  have last := prefixConsCongr old z new z equal ⟨refl z⟩
  have rest := prefixConsCongr dst _ dst _ ⟨refl dst⟩ last
  have moved := prefixConsCongr src _ src _ ⟨refl src⟩ rest
  apply inputsTransport (checkedFrame scalar) (suc z) ![frameTerm src dst old] ![frameTerm src dst new] _ checked
  intro i
  obtain rfl := Fin.eq_zero i
  exact moved

private theorem moveSlot (idx src dst ty : OTerm α) (same : D B Γ (eqn src dst))
    (slot : G B Γ slotCheck (suc z) ![idx,src,ty]) :
    G B Γ slotCheck (suc z) ![idx,dst,ty] :=
  inputsTransport slotCheck (suc z) ![idx,src,ty] ![idx,dst,ty]
    (fun i => Fin.cases ⟨refl idx⟩ (Fin.cases same (Fin.cases ⟨refl ty⟩ (fun j => Fin.elim0 j))) i) slot

private theorem moveCursor (idx state old new : OTerm α) (equal : D B Γ (eqn old new))
    (held : D B Γ (repeatGraph cursorStep state idx (rawCons old z))) :
    D B Γ (repeatGraph cursorStep state idx (rawCons new z)) :=
  inputsTransport (repeatProgram cursorStep) state ![idx,rawCons old z] ![idx,rawCons new z]
    (fun i => Fin.cases ⟨refl idx⟩ (Fin.cases
      (prefixConsCongr old z new z equal ⟨refl z⟩) (fun j => Fin.elim0 j)) i) held

private theorem emptyResult (scalar : Program 1) (idx src dst entries ty state : OTerm α)
    (empty : D B Γ (eqn entries z))
    (checked : G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst entries])
    (slot : G B Γ slotCheck (suc z) ![idx,src,ty])
    (cursor : D B Γ (repeatGraph cursorStep state idx (rawCons entries z))) :
    D B Γ (cursorTypingResult scalar dst ty state) := by
  have same := (exact_CheckedFrameNilSource scalar B α Γ src dst).mp (moveFrame scalar src dst entries z empty checked)
  have atDst := moveSlot idx src dst ty same slot
  have current := moveCursor idx state entries z empty cursor
  have fromEmpty := exact_EmptyCursorRepeat B α Γ idx
  obtain ⟨shape⟩ := valueUnique (repeatProgram cursorStep) state (rawCons z idx)
    ![idx,rawCons z z] current fromEmpty
  obtain ⟨bound⟩ := atDst
  exact exact_CursorTypingExhausted scalar dst ty state idx ⟨.conjunctionIntroduction shape bound⟩

private theorem runCases (scalar : Program 1) (idx src dst entries ty state : OTerm α)
    (given : D B Γ (cursorTypingInputs scalar idx src dst entries ty state))
    (found : ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (store arg rest prior : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm prior (dst.relabel j) rest] →
      G B Δ (typedFrameEntry scalar) (suc z) ![rawCons store arg,suc prior,dst.relabel j] →
      G B Δ scalar (suc z) ![arg] →
      G B Δ slotCheck (suc z) ![idx.relabel j,rawCons store prior,ty.relabel j] →
      D B Δ (repeatGraph cursorStep (state.relabel j) (idx.relabel j) (rawCons (rawCons (rawCons store arg) rest) z)) →
      D B Δ (cursorTypingResult scalar (dst.relabel j) (ty.relabel j) (state.relabel j))) :
    D B Γ (cursorTypingResult scalar dst ty state) := by
  obtain ⟨premise⟩ := given
  have original : G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst entries] :=
    ⟨.conjunctionLeft premise⟩
  have slot : G B Γ slotCheck (suc z) ![idx,src,ty] :=
    ⟨.conjunctionLeft (.conjunctionRight premise)⟩
  have cursor : D B Γ (repeatGraph cursorStep state idx (rawCons entries z)) :=
    ⟨.conjunctionRight (.conjunctionRight premise)⟩
  let goal := cursorTypingResult scalar dst ty state
  apply exact_CheckedFrameParserCases scalar B α Γ src dst entries goal original
  intro β j Δ scratch keep parse _
  let s := src.relabel j
  let d := dst.relabel j
  let e := entries.relabel j
  let i := idx.relabel j
  let v := ty.relabel j
  let o := state.relabel j
  have atFrame := renameInto original j Δ keep
  have atIndex := renameInto slot j Δ keep
  have atCursor := renameInto cursor j Δ keep
  simp only [programRename,oneRename,frameTerm,rawConsRename,zRelabel,sucRelabel] at atFrame
  simp only [programRename,tripleInputsRename,zRelabel,sucRelabel] at atIndex
  simp only [repeatRename,rawConsRename,zRelabel] at atCursor
  apply exact_ParsedFrameListCases B β Δ e scratch (goal.relabel j) parse
  · let extra := eqn e z
    let Ξ := extra :: Δ
    have weakenHere {p : Formula β} (h : D B Δ p) : D B Ξ p := h.map
      (Derivation.weakening (fun r hr => List.mem_cons_of_mem extra hr))
    simp only [goal,cursorTypingResultRename]
    exact emptyResult scalar i s d e v o ⟨.hypothesis List.mem_cons_self⟩
      (weakenHere atFrame) (weakenHere atIndex) (weakenHere atCursor)
  · intro γ k Ξ entry tail stay split
    let m := k ∘ j
    let si := src.relabel m
    let di := dst.relabel m
    let ei := entries.relabel m
    have retain := keepsComp Γ Δ Ξ j k keep stay
    have pre := renameInto original m Ξ retain
    simp only [programRename,oneRename,frameTerm,rawConsRename,zRelabel,sucRelabel] at pre
    have eCons : D B Ξ (eqn ei (rawCons entry tail)) := by
      simpa only [ei,e,m,Term.relabel_relabel] using split
    have ready := moveFrame scalar si di ei (rawCons entry tail) eCons pre
    rw [formulaRelabelComposition]
    apply exact_CheckedFramePackedHeadCases scalar B γ Ξ si di entry tail (goal.relabel m) ready
    intro δ l Ω store arg prior stay' entryEq srcEq remaining admissible valid
    let q := l ∘ m
    let raw := entries.relabel q
    let y := tail.relabel l
    let p := rawCons store arg
    let args := rawCons p y
    let d' := dst.relabel q
    let s' := src.relabel q
    let i' := idx.relabel q
    let v' := ty.relabel q
    let o' := state.relabel q
    have all := keepsComp Γ Ξ Ω m l retain stay'
    have oldSlot := renameInto slot q Ω all
    have oldCursor := renameInto cursor q Ω all
    have oldEntries := renameInto eCons l Ω stay'
    simp only [programRename,tripleInputsRename,zRelabel,sucRelabel] at oldSlot
    simp only [repeatRename,rawConsRename,zRelabel] at oldCursor
    simp only [ID1Completion.InternalSliceInductionSyntaxProof.eqnRename,rawConsRename,ei,Term.relabel_relabel] at oldEntries
    have newEntries := prefixConsCongr (entry.relabel l) y p y entryEq ⟨refl y⟩
    have exactEntries : D B Ω (eqn raw args) := by
      obtain ⟨a⟩ := oldEntries
      obtain ⟨b⟩ := newEntries
      exact ⟨trans a b⟩
    have sameSource : D B Ω (eqn s' (rawCons store prior)) := by
      simpa only [s',si,q,Term.relabel_relabel] using srcEq
    have bound := moveSlot i' s' (rawCons store prior) v' sameSource oldSlot
    have trace := moveCursor i' o' raw args exactEntries oldCursor
    rw [formulaRelabelComposition]
    simp only [goal,cursorTypingResultRename]
    exact found δ q Ω store arg y prior all
      (by simpa only [q,di,Term.relabel_relabel] using remaining)
      (by simpa only [q,di,Term.relabel_relabel] using admissible) valid bound trace

private theorem rowZero (scalar : Program 1) (src dst entries ty state : OTerm α)
    (given : D B Γ (cursorTypingInputs scalar z src dst entries ty state)) :
    D B Γ (cursorTypingResult scalar dst ty state) := by
  apply runCases scalar z src dst entries ty state given
  intro β j Δ store arg rest prior _ _ entry valid bound cursor
  let d := dst.relabel j
  let t := ty.relabel j
  let o := state.relabel j
  let oldCell := rawCons store arg
  let newCell := rawCons t arg
  let oldState := rawCons (rawCons oldCell rest) z
  let newState := rawCons (rawCons newCell rest) z
  simp only [zRelabel] at bound cursor
  have stamped := (exact_LexicalSlotNewest B β Δ store prior t).mp bound
  have cell := prefixConsCongr store arg t arg stamped ⟨refl arg⟩
  have packed := prefixConsCongr oldCell rest newCell rest cell ⟨refl rest⟩
  have retaped := prefixConsCongr (rawCons oldCell rest) z (rawCons newCell rest) z packed ⟨refl z⟩
  have atOld := repeatZeroRecover cursorStep o oldState cursor
  obtain ⟨a⟩ := atOld
  obtain ⟨b⟩ := retaped
  have actual : G B Δ (typedFrameEntry scalar) (suc z) ![newCell,suc prior,d] :=
    inputsTransport (typedFrameEntry scalar) (suc z) ![oldCell,suc prior,d] ![newCell,suc prior,d]
      (fun i => Fin.cases cell (Fin.cases ⟨refl (suc prior)⟩ (Fin.cases ⟨refl d⟩ (fun k => Fin.elim0 k))) i) entry
  obtain ⟨checked⟩ := actual
  obtain ⟨selected⟩ := valid
  exact exact_CursorTypingMatched scalar d t o arg rest prior
    ⟨.conjunctionIntroduction (trans a b) (.conjunctionIntroduction checked selected)⟩

private theorem rowSucc (scalar : Program 1) (n src dst entries ty state : OTerm α)
    (prior : D B Γ (cursorTypingAt scalar n))
    (given : D B Γ (cursorTypingInputs scalar (suc n) src dst entries ty state)) :
    D B Γ (cursorTypingResult scalar dst ty state) := by
  apply runCases scalar (suc n) src dst entries ty state given
  intro β j Δ store arg rest old retain checked _ _ slot cursor
  let i := n.relabel j
  let d := dst.relabel j
  let t := ty.relabel j
  let o := state.relabel j
  simp only [sucRelabel] at slot cursor
  have older := (exact_LexicalSlotOlder B β Δ i store old t).mp slot
  have suffix := (exact_CursorRepeatAcrossPush B β Δ (rawCons store arg) rest i o).mpr cursor
  have rule := renameInto prior j Δ retain
  rw [cursorTypingAtRename] at rule
  obtain ⟨recurrence⟩ := exact_CursorTypingAt scalar i old d rest t o rule
  obtain ⟨a⟩ := checked
  obtain ⟨b⟩ := older
  obtain ⟨c⟩ := suffix
  exact ⟨.implicationElimination recurrence (.conjunctionIntroduction a (.conjunctionIntroduction b c))⟩

theorem exact_OpenCursorTyping : OpenCursorTyping := by
  intro scalar B α Γ index
  apply exact_CursorTypingInduction scalar index
  · apply exact_CursorTypingIntro
    intro β j Δ src dst entries ty state _
    simp only [zRelabel]
    apply Nonempty.map Derivation.implicationIntroduction
    exact rowZero scalar src dst entries ty state ⟨.hypothesis List.mem_cons_self⟩
  · intro β Δ n held
    apply exact_CursorTypingIntro
    intro γ j Ξ src dst entries ty state retain
    have prior := renameInto held j Ξ retain
    rw [cursorTypingAtRename] at prior
    simp only [sucRelabel]
    apply Nonempty.map Derivation.implicationIntroduction
    exact rowSucc scalar (n.relabel j) src dst entries ty state
      (prior.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h)))
      ⟨.hypothesis List.mem_cons_self⟩

#print axioms exact_OpenCursorTyping

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingProofV1
