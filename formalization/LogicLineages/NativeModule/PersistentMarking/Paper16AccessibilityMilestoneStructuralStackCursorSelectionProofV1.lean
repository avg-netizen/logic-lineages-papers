module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSelectionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixRepeatProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! A reached suffix supplies the actual selected address and its physical shift.
Frozen target SHA-256 `651bc93f223265977c2b9665d089fb60250b794f0486abaa0fa63a53bcb47df5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSelectionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph consEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame typedFrameFold)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
  (exact_CheckedFrameParserCases exact_CheckedFrameAtParse)
open Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1 (exact_CheckedFramePackedHeadCases)
open Paper16AccessibilityMilestoneStructuralStackFrameListProofV1 (exact_ParsedFrameListCases)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
  (exact_CursorSuffixCases exact_CursorSuffixIntro)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixRepeatProofV1 (exact_CursorRepeatSuffix)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2 (exact_MatrixSlotCursor)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneStructuralStackCursorSelectionTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem changeHead (a b t : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn a b))) :
    Nonempty (Derivation B Γ (eqn (rawCons a t) (rawCons b t))) := by
  have changed := headTransport fieldCons (rawCons a t) a b ![t] same (consGraph a t)
  simpa only [rawCons] using consEquation (rawCons a t) b t changed

private theorem continueAtParser (scalar : Program 1) (source dst state rest extra code : OTerm α)
    (goal : Formula α)
    (pair : Nonempty (Derivation B Γ (eqn state (rawCons rest extra))))
    (parsed : G B Γ parser (suc code) ![rest])
    (fold : G B Γ (typedFrameFold scalar) (suc source) ![code,dst])
    (onNil : Nonempty (Derivation B (eqn rest z :: Γ) goal))
    (onHit : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (store arg tail offset : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (state.relabel j)
        (rawCons (rawCons (rawCons store arg) tail) offset))) →
      G B Δ scalar (suc z) ![arg] →
      Nonempty (Derivation B Δ (goal.relabel j))) : Nonempty (Derivation B Γ goal) := by
  apply exact_ParsedFrameListCases B α Γ rest code goal parsed onNil
  intro β j Δ entry tail keep shell
  let literal := rawCons entry tail
  let old := rest.relabel j
  let offset := extra.relabel j
  let dest := dst.relabel j
  let src := source.relabel j
  have read := renameInto parsed j Δ keep
  simp only [programRename,oneRename,sucRelabel] at read
  have moved := headTransport parser (suc (code.relabel j)) old literal
    (fun i => Fin.elim0 i) shell read
  have passed := renameInto fold j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at passed
  have accepted := (exact_CheckedFrameAtParse scalar B β Δ src dest literal (code.relabel j) moved).mpr passed
  have same := renameInto pair j Δ keep
  simp only [eqnRelabel,rawConsRename] at same
  obtain ⟨assembled⟩ := changeHead old literal offset shell
  have shape : Nonempty (Derivation B Δ (eqn (state.relabel j) (rawCons literal offset))) :=
    same.map (fun r => trans r assembled)
  apply exact_CheckedFramePackedHeadCases scalar B β Δ src dest entry tail (goal.relabel j) accepted
  intro γ k omega store arg prior stay mapped _ _ _ acceptedArg
  let m := k ∘ j
  have before := renameInto shape k omega stay
  simp only [eqnRelabel,rawConsRename,literal,Term.relabel_relabel] at before
  obtain ⟨change⟩ := changeHead (entry.relabel k) (rawCons store arg) (tail.relabel k) mapped
  obtain ⟨frameChange⟩ := changeHead (rawCons (entry.relabel k) (tail.relabel k))
    (rawCons (rawCons store arg) (tail.relabel k)) (offset.relabel k) ⟨change⟩
  have matched : Nonempty (Derivation B omega (eqn (state.relabel m)
      (rawCons (rawCons (rawCons store arg) (tail.relabel k)) (offset.relabel k)))) :=
    by simpa only [m,Term.relabel_relabel] using before.map (fun h => trans h frameChange)
  rw [formulaRelabelComposition]
  exact onHit γ m omega store arg (tail.relabel k) (offset.relabel k)
    (keepsComp Γ Δ omega j k keep stay) matched acceptedArg

theorem exact_CursorSuffixSelectedCases : CursorSuffixSelectedCases := by
  intro scalar B α Γ dst state goal held nil hit
  apply exact_CursorSuffixCases scalar B α Γ dst state goal held
  intro β j Δ source rest extra keep shell checked
  apply exact_CheckedFrameParserCases scalar B β Δ source (dst.relabel j) rest (goal.relabel j) checked
  intro γ k omega code stay read fold
  let m := k ∘ j
  let destination := (dst.relabel j).relabel k
  let current := (state.relabel j).relabel k
  let remaining := rest.relabel k
  let excess := extra.relabel k
  have pair := renameInto shell k omega stay
  simp only [eqnRelabel,rawConsRename] at pair
  have retained := keepsComp Γ Δ omega j k keep stay
  apply continueAtParser scalar (source.relabel k) destination current remaining excess code
    ((goal.relabel j).relabel k) pair read fold
  · let f := eqn remaining z
    have toNil : Nonempty (Derivation B (f :: omega) (eqn remaining z)) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨short⟩ := changeHead remaining z excess toNil
    have final : Nonempty (Derivation B (f :: omega) (eqn (state.relabel m) (rawCons z excess))) :=
      by simpa only [m,current,Term.relabel_relabel] using pair.map (fun h => trans (addHyp h f) short)
    have answer := nil γ m (f :: omega) excess (fun p hp => List.mem_cons_of_mem _ (retained p hp)) final
    simpa only [m,formulaRelabelComposition] using answer
  · intro η w ξ ty arg tail offset intact atState scalarOK
    let r := w ∘ m
    have transKeep := keepsComp Γ omega ξ m w retained intact
    have final : Nonempty (Derivation B ξ (eqn (state.relabel r)
        (rawCons (rawCons (rawCons ty arg) tail) offset))) := by
      simpa only [r,m,current,Term.relabel_relabel] using atState
    have answer := hit η r ξ ty arg tail offset transKeep final scalarOK
    simpa only [r,m,formulaRelabelComposition] using answer

theorem exact_CheckedMatrixCursor : CheckedMatrixCursor := by
  intro scalar B α Γ src dst bare depth ty index count state checked sub physical
  let start := rawCons bare z
  have initial := exact_CursorSuffixIntro scalar B α Γ dst start src bare z ⟨refl _⟩ checked
  have actual := (exact_MatrixSlotCursor B α Γ bare depth ty index count state sub).mp physical
  exact exact_CursorRepeatSuffix scalar B α Γ dst start count state initial actual

theorem exact_OpenInstalledShiftHitCases : OpenInstalledShiftHitCases := by
  intro Va headers B α Γ amount raw goal H valid use
  apply exact_MatrixTermReportCases matrixShiftBound B α Γ amount z raw goal
  intro β j Δ row result keep _ _ computed
  have accepted := renameInto valid j Δ keep
  simp only [programRename,oneRename,sucRelabel,zRelabel] at accepted
  have run := (exact_OpenInstalledMatrixShiftReport Va headers B β Δ
    (raw.relabel j) (amount.relabel j) (suc result) accepted).mpr
    (by simpa only [zRelabel,matrixShiftValue] using computed)
  exact use β j Δ result keep run

#print axioms exact_CursorSuffixSelectedCases
#print axioms exact_CheckedMatrixCursor
#print axioms exact_OpenInstalledShiftHitCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSelectionProofV1
