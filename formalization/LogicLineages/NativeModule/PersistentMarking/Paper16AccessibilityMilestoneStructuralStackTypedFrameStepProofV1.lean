module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Exact open source-prefix step, with a recovered previous source.
Frozen target SHA-256 `048d2165c0104956e70fcbf782a17d9bc168fedb43de537c29c11237cd5b2639`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof
  (valueUnique projectionValue successorValue compositionValue programRename outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc congSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
open Paper16AccessibilityMilestoneStructuralStackTypedFrameStepTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev inspectEntry (scalar : Program 1) : Program 3 :=
  conjunction (callOne scalar entryArg)
    (conjunction (binary equalityTest (callOne rawContext entryArg) (.projection 2))
      (binary equalityTest (callOne rawResult entryArg) entryType))

private abbrev previous : Program 3 := callOne predecessor (.projection 1)
private abbrev emitted : Program 3 := callOne .succ (consOf entryType previous)
private abbrev guarded (scalar : Program 1) : Program 3 := branch (typedFrameEntry scalar) (constantZero 3) emitted

private theorem compose {n : Nat} (p : Program 1) (q : Program n) (o v : OTerm α)
    (xs : Fin n → OTerm α) (outer : G B Γ p o ![v]) (inner : G B Γ q v xs) :
    G B Γ (callOne p q) o xs := by
  apply compositionValue p (fun _ : Fin 1 => q) o xs ![v] outer
  intro i
  obtain rfl := Fin.eq_zero i
  exact inner

private theorem zeroConflict {n : Nat} (xs : Fin n → OTerm α) (o : OTerm α)
    (out : G B Γ (constantZero n) (suc o) xs) :
    Nonempty (Derivation B Γ ⊥) := by
  obtain ⟨no⟩ := valueUnique (constantZero n) (suc o) z xs out (constantZeroValue xs)
  exact ⟨sucNeZeroApply no⟩

theorem exact_TypedFrameStepAtSource : TypedFrameStepAtSource := by
  intro scalar B α Γ ty arg prior dst src
  let raw := rawCons ty arg
  let xs : Fin 3 → OTerm α := ![raw,suc prior,dst]
  let source := rawCons ty prior
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) ty arg
  have readHead : G B Γ entryType ty xs :=
    compose cellHead (.projection 0) ty raw xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ (projectionValue 0 xs)
  have readPrevious : G B Γ previous prior xs :=
    compose predecessor (.projection 1) prior (suc prior) xs (predecessorSuccessor prior) (projectionValue 1 xs)
  have payload : G B Γ (consOf entryType previous) source xs :=
    consOfGraph entryType previous ty prior xs readHead readPrevious
  have exactOutput : G B Γ emitted (suc source) xs :=
    compose .succ (consOf entryType previous) (suc source) source xs (successorValue ![source]) payload
  constructor
  · intro held
    obtain ⟨routed⟩ := successorBranchElim (.projection 1) (constantZero 3) (guarded scalar)
      (suc src) prior xs (projectionValue 1 xs) held
    let P := programGraph (inspectEntry scalar) (suc z) xs
    let goal := programGraph (typedFrameEntry scalar) (suc z) xs ⊓ eqn src source
    have yes : Derivation B (P :: Γ) goal := by
      have head : G B (P :: Γ) (entryField cellGood) (suc z) xs :=
        compose cellGood (.projection 0) (suc z) raw xs
          ⟨addHyp (Derivation.conjunctionLeft cell) P⟩ (projectionValue 0 xs)
      let guard := Classical.choice (conjunctionAccept (entryField cellGood) (inspectEntry scalar) xs head
        ⟨Derivation.hypothesis List.mem_cons_self⟩)
      have observed := successorBranchElim (typedFrameEntry scalar) (constantZero 3) emitted
        (suc src) z xs ⟨guard⟩ ⟨addHyp routed P⟩
      let wanted := Classical.choice exactOutput
      let same := Classical.choice
        (valueUnique emitted (suc src) (suc source) xs observed ⟨addHyp wanted P⟩)
      exact Derivation.conjunctionIntroduction guard (cancelSuc same)
    have no : Derivation B (P.not :: Γ) goal := by
      let H := entryField cellGood
      let T := inspectEntry scalar
      have head : G B (P.not :: Γ) H (suc z) xs :=
        compose cellGood (.projection 0) (suc z) raw xs
          ⟨addHyp (Derivation.conjunctionLeft cell) P.not⟩ (projectionValue 0 xs)
      have fail : G B (P.not :: Γ) (typedFrameEntry scalar) z xs :=
        successorBranchIntro (normalize H) (constantZero 3) (normalize T) z z xs
          (normalizeAccept H xs head) (normalizeReject T xs ⟨Derivation.hypothesis List.mem_cons_self⟩)
      have rejected := zeroBranchElim (typedFrameEntry scalar) (constantZero 3) emitted
        (suc src) xs fail ⟨addHyp routed P.not⟩
      exact Derivation.explosion (Classical.choice (zeroConflict xs src rejected))
    let found : Derivation B Γ goal := disjunctionElimination (excludedMiddle P)
      (Derivation.implicationIntroduction yes) (Derivation.implicationIntroduction no)
    exact ⟨⟨Derivation.conjunctionLeft found⟩,⟨Derivation.conjunctionRight found⟩⟩
  · rintro ⟨accepted,same⟩
    have correct : G B Γ emitted (suc src) xs :=
      outputTransport emitted (suc source) (suc src) xs (same.map (fun e => congSuc (symm e))) exactOutput
    have inner : G B Γ (guarded scalar) (suc src) xs :=
      successorBranchIntro (typedFrameEntry scalar) (constantZero 3) emitted (suc src) z xs accepted correct
    exact successorBranchIntro (.projection 1) (constantZero 3) (guarded scalar)
      (suc src) prior xs (projectionValue 1 xs) inner

theorem exact_TypedFrameStepPreviousCases : TypedFrameStepPreviousCases := by
  intro scalar B α Γ ty arg p dst src goal held use
  apply optionGraphCases (.projection 0) ![p] goal
  · intro β j Δ keep zero
    rw [unaryInputsRename] at zero
    let previous' := p.relabel j
    let source := src.relabel j
    let xs : Fin 3 → OTerm β := ![rawCons (ty.relabel j) (arg.relabel j),previous',dst.relabel j]
    have eq := valueUnique (.projection 0) previous' z (![previous'] : Fin 1 → OTerm β)
      (projectionValue 0 (![previous'] : Fin 1 → OTerm β)) zero
    have test : G B Δ (.projection 1) z xs :=
      outputTransport (.projection 1) previous' z xs eq (projectionValue 1 xs)
    have ran := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel] at ran
    have bad := zeroBranchElim (.projection 1) (constantZero 3) (guarded scalar) (suc source) xs test ran
    exact (zeroConflict xs source bad).map Derivation.explosion
  · intro β j Δ prior keep accepted
    rw [unaryInputsRename] at accepted
    let previous' := p.relabel j
    let source := src.relabel j
    let packed := rawCons (ty.relabel j) (arg.relabel j)
    let d := dst.relabel j
    have eq := valueUnique (.projection 0) previous' (suc prior) (![previous'] : Fin 1 → OTerm β)
      (projectionValue 0 (![previous'] : Fin 1 → OTerm β)) accepted
    have ran := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel] at ran
    have moved := inputsTransport (typedFrameStep scalar) (suc source) ![packed,previous',d] ![packed,suc prior,d]
      (fun i => Fin.cases (show Nonempty (Derivation B Δ (eqn packed packed)) from ⟨refl _⟩)
        (Fin.cases eq (Fin.cases (show Nonempty (Derivation B Δ (eqn d d)) from ⟨refl _⟩)
          (fun k => Fin.elim0 k))) i) ran
    obtain ⟨checked,eqSource⟩ :=
      (exact_TypedFrameStepAtSource scalar B β Δ (ty.relabel j) (arg.relabel j) prior d source).mp moved
    exact use β j Δ prior keep eq checked eqSource

#print axioms exact_TypedFrameStepAtSource
#print axioms exact_TypedFrameStepPreviousCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepProofV1

