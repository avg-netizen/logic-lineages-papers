module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSuccessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionSyntaxProof

/-! Open the same checked frame at a completely symbolic head entry.
Frozen target SHA-256 `3398b677b6beb1e3c98f63e0561348cbeeab41496a558f2257fda5928f6daae7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalSliceInductionSyntaxProof (eqnRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellTargets (certifiedCell)
open NumberedWindowInternalSparseFieldCellSuccessProof (cellToCons)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consEquation consGraph)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1 (exact_CheckedFrameParserCases)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadProofV1 (exact_CheckedFrameHeadCases)
open Paper16AccessibilityMilestoneStructuralStackFrameEntryCellProofV1 (exact_TypedFrameFoldEntryCell)
open Paper16AccessibilityMilestoneStructuralStackParsedConsProofV1 (exact_ParsedConsScratch)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackFramePackedHeadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameRename {β : Type} (j : α → β) (src dst bare : OTerm α) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem unaryCons {X : Type} (value : X) :
    Fin.cons value Fin.elim0 = (![value] : Fin 1 → X) := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

theorem exact_GoodPackedCellCases : GoodPackedCellCases := by
  intro B α Γ cell goal good use
  apply programCases cellHead ![cell] goal
  intro β j Δ head keep readHead
  rw [unaryInputsRename,unaryCons] at readHead
  let source := cell.relabel j
  apply programCases cellTail ![source] (goal.relabel j)
  intro γ k omega tail stay readTail
  rw [unaryInputsRename,unaryCons] at readTail
  let m := k ∘ j
  have retains := keepsComp Γ Δ omega j k keep stay
  have valid := renameInto good m omega retains
  have first := renameInto readHead k omega stay
  simp only [programRename,unaryInputsRename,unaryCons,sucRelabel,zRelabel] at valid
  simp only [programRename,unaryInputsRename,unaryCons] at first
  have cert : Nonempty (Derivation B omega (certifiedCell (cell.relabel m) (head.relabel k) tail)) := by
    obtain ⟨bit⟩ := valid
    obtain ⟨left⟩ := first
    obtain ⟨right⟩ := readTail
    exact ⟨.conjunctionIntroduction bit (.conjunctionIntroduction
      (by simpa only [source,m,Term.relabel_relabel] using left)
      (by simpa only [source,m,Term.relabel_relabel] using right))⟩
  let n := cell.relabel m
  let h := head.relabel k
  have pair := consEquation n h tail (cellToCons n h tail cert)
  rw [formulaRelabelComposition]
  exact use γ m omega h tail retains (by simpa only [rawCons] using pair)

private theorem checkedConsEntry (scalar : Program 1) (src dst entry bare : OTerm α)
    (held : G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst (rawCons entry bare)]) :
    G B Γ cellGood (suc z) ![entry] := by
  let goal := programGraph cellGood (suc z) ![entry]
  apply exact_CheckedFrameParserCases scalar B α Γ src dst (rawCons entry bare) goal held
  intro β j Δ code keep parsed fold
  simp only [rawConsRename] at parsed
  have expected : (goal.relabel j) = programGraph cellGood (suc z) ![entry.relabel j] := by
    simp only [goal,programRename,unaryInputsRename,unaryCons,sucRelabel,zRelabel]
  rw [expected]
  apply exact_ParsedConsScratch B β Δ (entry.relabel j) (bare.relabel j) code _ parsed
  intro γ k omega scratch stay _ cons
  simp only [programRename,unaryInputsRename,unaryCons,sucRelabel,zRelabel]
  have running := renameInto fold k omega stay
  simp only [programRename,binaryInputsRename,sucRelabel] at running
  exact exact_TypedFrameFoldEntryCell scalar B γ omega ((entry.relabel j).relabel k)
    (code.relabel k) scratch ((src.relabel j).relabel k) ((dst.relabel j).relabel k) cons running

private theorem consCongr (a b c d : OTerm α)
    (left : Nonempty (Derivation B Γ (eqn a c)))
    (right : Nonempty (Derivation B Γ (eqn b d))) :
    Nonempty (Derivation B Γ (eqn (rawCons a b) (rawCons c d))) := by
  have moved := inputsTransport fieldCons (rawCons a b) ![a,b] ![c,d]
    (fun i => Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i) (consGraph a b)
  simpa only [rawCons] using consEquation (rawCons a b) c d moved

theorem exact_CheckedFramePackedHeadCases : CheckedFramePackedHeadCases := by
  intro scalar B α Γ src dst entry bare goal held use
  have good := checkedConsEntry scalar src dst entry bare held
  apply exact_GoodPackedCellCases B α Γ entry goal good
  intro β j Δ ty arg keep pair
  let source := src.relabel j
  let dest := dst.relabel j
  let env := bare.relabel j
  let old := frameTerm source dest (rawCons (entry.relabel j) env)
  let new := frameTerm source dest (rawCons (rawCons ty arg) env)
  have original := renameInto held j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel,zRelabel,frameRename,rawConsRename] at original
  have entries := consCongr (entry.relabel j) env (rawCons ty arg) env pair ⟨refl env⟩
  have packed := consCongr (rawCons (entry.relabel j) env) z (rawCons (rawCons ty arg) env) z entries ⟨refl z⟩
  have inner := consCongr dest _ dest _ ⟨refl dest⟩ packed
  have same : Nonempty (Derivation B Δ (eqn old new)) :=
    consCongr source _ source _ ⟨refl source⟩ inner
  have appeared : G B Δ (checkedFrame scalar) (suc z) ![new] :=
    headTransport (checkedFrame scalar) (suc z) old new (fun i => Fin.elim0 i) same original
  apply exact_CheckedFrameHeadCases scalar B β Δ source dest ty arg env (goal.relabel j) appeared
  intro γ k omega prior stay sourceEq checked entryOK scalarOK
  let m := k ∘ j
  have originalPair := renameInto pair k omega stay
  simp only [eqnRename,rawConsRename,Term.relabel_relabel] at originalPair
  have complete := use γ m omega (ty.relabel k) (arg.relabel k) prior
    (keepsComp Γ Δ omega j k keep stay) (by simpa only [m] using originalPair)
    (by simpa only [m,source,Term.relabel_relabel] using sourceEq)
    (by simpa only [m,env,dest,Term.relabel_relabel] using checked)
    (by simpa only [m,dest,Term.relabel_relabel] using entryOK) scalarOK
  simpa only [m,formulaRelabelComposition] using complete

#print axioms exact_GoodPackedCellCases
#print axioms exact_CheckedFramePackedHeadCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1
