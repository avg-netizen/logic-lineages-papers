module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverAuxApplicationsTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterDefinitions

/-! Recover the physical cell check from the actual positive fold.
Frozen target SHA-256 `dc5d1f81dfd472722736e5195171366912eeaa410356bbba604e4783ebeccac9`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionProof (consForward stepCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
open Paper16AccessibilityMilestoneStructuralStackFrameEntryCellTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev rest (scalar : Program 1) : Program 3 :=
  conjunction (callOne scalar entryArg)
    (conjunction (binary equalityTest (callOne rawContext entryArg) (.projection 2))
      (binary equalityTest (callOne rawResult entryArg) entryType))

private abbrev emitted : Program 3 :=
  callOne .succ (consOf entryType (callOne predecessor (.projection 1)))

private abbrev priorStep (scalar : Program 1) : Program 3 :=
  branch (typedFrameEntry scalar) (constantZero 3) emitted

private theorem rejectStep (xs : Fin 3 → OTerm α) (src : OTerm α)
    (wrong : G B Γ (constantZero 3) (suc src) xs) : Nonempty (Derivation B Γ ⊥) := by
  obtain ⟨contradiction⟩ := valueUnique (constantZero 3) (suc src) z xs wrong (constantZeroValue xs)
  exact ⟨sucNeZeroApply contradiction⟩

private theorem stepAfterPrevious (scalar : Program 1) (xs : Fin 3 → OTerm α)
    (entry src prior : OTerm α)
    (onEntry : G B Γ (.projection 0) entry xs)
    (onPrior : G B Γ (.projection 1) (suc prior) xs)
    (step : G B Γ (typedFrameStep scalar) (suc src) xs) :
    G B Γ cellGood (suc z) ![entry] := by
  let p := entryField cellGood
  let test := programGraph p (suc z) xs
  have nonzero := successorBranchElim (.projection 1) (constantZero 3) (priorStep scalar)
    (suc src) prior xs onPrior step
  apply formulaCases test (programGraph cellGood (suc z) ![entry])
  · apply compositionRecover cellGood (fun _ : Fin 1 => .projection 0) (suc z) xs ![entry]
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro i
    obtain rfl := Fin.eq_zero i
    exact onEntry.map (fun h => addHyp h test)
  · have zero : G B (test.not :: Γ) (typedFrameEntry scalar) z xs :=
      zeroBranchIntro (normalize p) (constantZero 3) (normalize (rest scalar)) z xs
      (normalizeReject p xs ⟨Derivation.hypothesis List.mem_cons_self⟩) (constantZeroValue xs)
    have wrong := zeroBranchElim (typedFrameEntry scalar) (constantZero 3) emitted (suc src)
      xs zero (nonzero.map (fun h => addHyp h test.not))
    exact (rejectStep xs src wrong).map Derivation.explosion

theorem exact_TypedFrameStepEntryCell : TypedFrameStepEntryCell := by
  intro scalar B α Γ entry previous dst src step
  let goal := programGraph cellGood (suc z) ![entry]
  apply optionGraphCases (.projection 0) ![previous] goal
  · intro β j Δ keep zero
    rw [unaryInputsRename] at zero
    let old := previous.relabel j
    let source := src.relabel j
    let xs : Fin 3 → OTerm β := ![entry.relabel j,old,dst.relabel j]
    have eq := valueUnique (.projection 0) old z (![old] : Fin 1 → OTerm β)
      (projectionValue 0 ![old]) zero
    have flag := outputTransport (.projection 1) old z xs eq (projectionValue 1 xs)
    have called := renameInto step j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel] at called
    have impossible := zeroBranchElim (.projection 1) (constantZero 3) (priorStep scalar)
      (suc source) xs flag called
    exact (rejectStep xs source impossible).map Derivation.explosion
  · intro β j Δ prior keep nonzero
    rw [unaryInputsRename] at nonzero
    let old := previous.relabel j
    let source := src.relabel j
    let xs : Fin 3 → OTerm β := ![entry.relabel j,old,dst.relabel j]
    have eq := valueUnique (.projection 0) old (suc prior) (![old] : Fin 1 → OTerm β)
      (projectionValue 0 ![old]) nonzero
    have flag := outputTransport (.projection 1) old (suc prior) xs eq (projectionValue 1 xs)
    have called := renameInto step j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel] at called
    simp only [goal,programRename,unaryInputsRename,sucRelabel,zRelabel]
    exact stepAfterPrevious scalar xs (entry.relabel j) source prior (projectionValue 0 xs) flag called

theorem exact_TypedFrameFoldEntryCell : TypedFrameFoldEntryCell := by
  intro scalar B α Γ entry code tail src dst cons checked
  let ps : Fin 1 → OTerm α := ![dst]
  let step := typedFrameStep scalar
  let goal := programGraph cellGood (suc z) ![entry]
  have called : Nonempty (Derivation B Γ (recGraph .succ step (suc src) code ps)) := checked
  have folded := consForward .succ step code entry tail (suc src) ps cons called
  apply stepCases .succ step (suc src) entry tail ps goal folded
  intro β j Δ result keep previous head
  have inputs : (fun i => (ps i).relabel j) = (![dst.relabel j] : Fin 1 → OTerm β) := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [inputs] at head
  simp only [sucRelabel] at head
  simp only [goal,programRename,unaryInputsRename,sucRelabel,zRelabel]
  exact exact_TypedFrameStepEntryCell scalar B β Δ (entry.relabel j) result
    (dst.relabel j) (src.relabel j) head

#print axioms exact_TypedFrameStepEntryCell
#print axioms exact_TypedFrameFoldEntryCell

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellProofV1
