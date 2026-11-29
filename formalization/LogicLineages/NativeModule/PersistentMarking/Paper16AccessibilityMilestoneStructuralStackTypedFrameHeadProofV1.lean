module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsBuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Read the checked argument and source before the newest stack entry.
Frozen target SHA-256 `7b02d5e8fb5cfaafaa857896c7afc827fb05c25dfec5365c906fbec17cfe0771`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique headTransport outputTransport programRename)
open ID1Completion.InternalEqualityTest (predecessor equalityTest)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParser (parser prependPayload prependResult)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenConsBuildProof (consFromPrepend)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextTail)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult)
open NumberedWindowInternalSparseFieldCell (cellGood)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
  (checkedFrame typedFrameFold typedFrameEntry entryType entryArg entryField)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
  (exact_CheckedFrameAtParse exact_CheckedFrameParserCases)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesProofV1 (exact_TypedFrameFoldConsCases)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem prependParser (entry bare scratch code : OTerm α)
    (old : G B Γ parser (suc scratch) ![bare])
    (cons : G B Γ consCode code ![entry,scratch]) :
    G B Γ parser (suc code) ![rawCons entry bare] := by
  let xs : Fin 2 → OTerm α := ![entry,suc scratch]
  let pred : Program 2 := .composition predecessor (fun _ : Fin 1 => .projection 1)
  have payload : G B Γ pred scratch xs := by
    apply compositionValue predecessor (fun _ : Fin 1 => .projection 1) scratch xs ![suc scratch]
      (predecessorSuccessor scratch)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  let addHead : Program 2 := .composition consCode ![.projection 0,pred]
  have packed : G B Γ addHead code xs := by
    apply compositionValue consCode ![.projection 0,pred] code xs ![entry,scratch] cons
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases payload (fun j => Fin.elim0 j)) i
  have tagged : G B Γ prependPayload (suc code) xs := by
    apply compositionValue .succ (fun _ : Fin 1 => addHead) (suc code) xs ![code] (successorValue ![code])
    intro i
    obtain rfl := Fin.eq_zero i
    exact packed
  have row : G B Γ prependResult (suc code) xs :=
    successorBranchIntro (.projection 1) (constantZero 2) prependPayload (suc code) scratch xs
      (projectionValue 1 xs) tagged
  exact consFromPrepend (suc code) (rawCons entry bare) entry bare (suc scratch) (consGraph entry bare) old row


theorem exact_TypedFrameEntryScalar : TypedFrameEntryScalar := by
  intro scalar B α Γ ty arg prior dst held
  let xs : Fin 3 → OTerm α := ![rawCons ty arg,prior,dst]
  let c := binary equalityTest (callOne rawContext entryArg) (.projection 2)
  let t := binary equalityTest (callOne rawResult entryArg) entryType
  let i := callOne scalar entryArg
  obtain ⟨shape⟩ := conjunctionRecover (entryField cellGood) (conjunction i (conjunction c t)) xs held
  obtain ⟨row⟩ := conjunctionRecover i (conjunction c t) xs ⟨Derivation.conjunctionRight shape⟩
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) ty arg
  have selected : G B Γ entryArg arg xs := by
    apply compositionValue cellTail (fun _ : Fin 1 => .projection 0) arg xs ![rawCons ty arg]
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight pair)⟩
    intro index
    obtain rfl := Fin.eq_zero index
    exact projectionValue 0 xs
  apply compositionRecover scalar (fun _ : Fin 1 => entryArg) (suc z) xs ![arg]
    ⟨Derivation.conjunctionLeft row⟩
  intro index
  obtain rfl := Fin.eq_zero index
  exact selected

private theorem splitParsedFrame (scalar : Program 1) (src dst ty arg bare code tail : OTerm α)
    (goal : Formula α)
    (parsed : G B Γ parser (suc code) ![rawCons (rawCons ty arg) bare])
    (old : G B Γ parser (suc tail) ![bare])
    (result : G B Γ (typedFrameFold scalar) (suc src) ![code,dst])
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons (ty.relabel j) prior))) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm prior (dst.relabel j) (bare.relabel j)] →
      G B Δ (typedFrameEntry scalar) (suc z)
        ![rawCons (ty.relabel j) (arg.relabel j),suc prior,dst.relabel j] →
      G B Δ scalar (suc z) ![arg.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) : Nonempty (Derivation B Γ goal) := by
  apply programCases consCode ![rawCons ty arg,tail] goal
  intro β j Δ actual keep built
  simp only [binaryInputsRename,rawConsRename] at built
  let bind := ty.relabel j
  let value := arg.relabel j
  let env := bare.relabel j
  let scratch := tail.relabel j
  let dest := dst.relabel j
  let source := src.relabel j
  have raw := renameInto parsed j Δ keep
  simp only [programRename,unaryInputsRename,rawConsRename,sucRelabel] at raw
  have prev := renameInto old j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel] at prev
  have folded := renameInto result j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at folded
  have fresh := prependParser (rawCons bind value) env scratch actual prev built
  have same := (valueUnique parser (suc (code.relabel j)) (suc actual) ![rawCons (rawCons bind value) env]
    raw fresh).map cancelSuc
  have actualFold := headTransport (typedFrameFold scalar) (suc source) (code.relabel j) actual
    ![dest] same folded
  apply exact_TypedFrameFoldConsCases scalar B β Δ bind value actual scratch source dest
    (goal.relabel j) built actualFold
  intro γ k omega prior stay priorFold entry scope
  let m := k ∘ j
  have both (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ omega := by
    rw [← formulaRelabelComposition j k p]
    exact stay _ (keep p hp)
  have capture := renameInto (show G B Δ parser (suc scratch) ![env] from prev) k omega stay
  simp only [programRename,unaryInputsRename,sucRelabel] at capture
  have checked := (exact_CheckedFrameAtParse scalar B γ omega prior (dest.relabel k)
    (env.relabel k) (scratch.relabel k) capture).mpr priorFold
  have scalarCall := exact_TypedFrameEntryScalar scalar B γ omega (bind.relabel k) (value.relabel k)
    (suc prior) (dest.relabel k) entry
  have returned := use γ m omega prior both
    (by simpa only [m,source,bind,Term.relabel_relabel] using scope)
    (by simpa only [m,dest,env,Term.relabel_relabel] using checked)
    (by simpa only [m,bind,value,dest,Term.relabel_relabel] using entry)
    (by simpa only [m,value,Term.relabel_relabel] using scalarCall)
  simpa only [m,formulaRelabelComposition] using returned

theorem exact_CheckedFrameHeadCases : CheckedFrameHeadCases := by
  intro scalar B α Γ src dst ty arg bare goal held use
  apply exact_CheckedFrameParserCases scalar B α Γ src dst (rawCons (rawCons ty arg) bare) goal held
  intro β j Δ code keep parsed folded
  simp only [rawConsRename] at parsed folded
  apply exact_ParsedContextTail B β Δ (rawCons (ty.relabel j) (arg.relabel j)) (bare.relabel j)
    code (goal.relabel j) parsed
  intro γ k omega tail stay previous
  let m := k ∘ j
  have both (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ omega := by
    rw [← formulaRelabelComposition j k p]
    exact stay _ (keep p hp)
  have full := renameInto parsed k omega stay
  simp only [programRename,unaryInputsRename,rawConsRename,sucRelabel,Term.relabel_relabel] at full
  have result := renameInto folded k omega stay
  simp only [programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] at result
  rw [formulaRelabelComposition]
  apply splitParsedFrame scalar (src.relabel m) (dst.relabel m) (ty.relabel m) (arg.relabel m)
    (bare.relabel m) (code.relabel k) tail (goal.relabel m) full
    (by simpa only [m,Term.relabel_relabel,parserGraph] using previous) result
  intro ζ h xi prior keep' eq checked entry scalarCall
  let j' := h ∘ m
  have retains (p : Formula α) (hp : p ∈ Γ) : p.relabel j' ∈ xi := by
    rw [← formulaRelabelComposition m h p]
    exact keep' _ (both p hp)
  have returned := use ζ j' xi prior retains
    (by simpa only [j',Term.relabel_relabel] using eq)
    (by simpa only [j',Term.relabel_relabel] using checked)
    (by simpa only [j',Term.relabel_relabel] using entry)
    (by simpa only [j',Term.relabel_relabel] using scalarCall)
  simpa only [j',formulaRelabelComposition] using returned

#print axioms exact_TypedFrameEntryScalar
#print axioms exact_CheckedFrameHeadCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadProofV1
