module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof

/-! Frozen target SHA-256 14e4429aa0be17fdd25fcd988b66e61b93129838cf6e3fd49fb8c9bb45c19f63. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPrependAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalApplicationValidityStackAppendListProof (consBackward)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique outputTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (slotAddress childAddress prependSlot)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1 (exact_OpenPrependSlotShape)
open Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem slotValue (L : Program 3) (types : List Nat) (ctx seed tail addr : OTerm α)
    (found : D B Γ (programGraph (childAddress L types) addr ![ctx,seed])) :
    D B Γ (programGraph (slotAddress L types) addr ![seed,tail,ctx]) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  apply compositionValue (childAddress L types) ![.projection 2,.projection 0] addr xs ![ctx,seed] found
  exact fun i => Fin.cases (projectionValue 2 xs)
    (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j)) i

private theorem zeroShape (L : Program 3) (types : List Nat) (ctx seed tail out : OTerm α)
    (zero : D B Γ (programGraph (childAddress L types) z ![ctx,seed]))
    (outRun : D B Γ (programGraph (prependSlot L types) out ![seed,tail,ctx])) :
    D B Γ (eqn out tail) := by
  let P := slotAddress L types
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  have selected := slotValue L types ctx seed tail z zero
  have v := zeroBranchElim P (.projection 1) (.composition consCode ![P,.projection 1]) out xs selected outRun
  exact valueUnique (.projection 1) out tail xs v (projectionValue 1 xs)

private theorem succShape (L : Program 3) (types : List Nat) (ctx seed tail out n : OTerm α)
    (positive : D B Γ (programGraph (childAddress L types) (suc n) ![ctx,seed]))
    (outRun : D B Γ (programGraph (prependSlot L types) out ![seed,tail,ctx])) :
    D B Γ (consGraph out (suc n) tail) := by
  let P := slotAddress L types
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  have selected := slotValue L types ctx seed tail (suc n) positive
  have v := successorBranchElim P (.projection 1) (.composition consCode ![P,.projection 1])
    out n xs selected outRun
  apply compositionRecover consCode ![P,.projection 1] out xs (Fin.cons (suc n) (Fin.cons tail Fin.elim0)) v
  exact fun i => Fin.cases selected (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i

theorem exact_PrependSlotCommutesAppend : PrependSlotCommutesAppend := by
  intro L types B α Γ ctx seed tail suffix joined prepTail prepJoined appended onTail onJoined
  let goal := appendGraph prepJoined prepTail suffix
  apply exact_OpenPrependSlotShape L types B α Γ seed tail ctx prepTail goal onTail
  · intro β j Δ keep zero eq
    change D B Δ ((appendGraph prepJoined prepTail suffix).relabel j)
    rw [appendRename]
    have a := renameInto appended j Δ keep
    rw [appendRename] at a
    have p := renameInto onJoined j Δ keep
    simp only [programRename,tripleInputsRename] at p
    have same := zeroShape L types (ctx.relabel j) (seed.relabel j) (joined.relabel j) (prepJoined.relabel j) zero p
    have altered := inputsTransport append (joined.relabel j) ![tail.relabel j,suffix.relabel j]
      ![prepTail.relabel j,suffix.relabel j]
      (fun i => Fin.cases (eq.map symm) (Fin.cases ⟨ID1Completion.InternalTagArithmeticSupportProof.refl _⟩
        (fun k => Fin.elim0 k)) i) a
    exact outputTransport append (joined.relabel j) (prepJoined.relabel j)
      ![prepTail.relabel j,suffix.relabel j] (same.map symm) altered
  · intro β j Δ n keep positive cell
    change D B Δ ((appendGraph prepJoined prepTail suffix).relabel j)
    rw [appendRename]
    have a := renameInto appended j Δ keep
    rw [appendRename] at a
    have p := renameInto onJoined j Δ keep
    simp only [programRename,tripleInputsRename] at p
    have c := succShape L types (ctx.relabel j) (seed.relabel j) (joined.relabel j) (prepJoined.relabel j) n positive p
    exact consBackward (prepTail.relabel j) (suc n) (tail.relabel j) (suffix.relabel j)
      (joined.relabel j) (prepJoined.relabel j) cell a c

#print axioms exact_PrependSlotCommutesAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPrependAppendProofV1
