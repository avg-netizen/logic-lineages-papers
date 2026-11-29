module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename projectionValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (slotAddress prependSlot childAddress addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1 (exact_OpenAddressSlotsCons)
open Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem prependKnown (L : Program 3) (types : List Nat) (ctx seed tail out n : OTerm α)
    (found : D B Γ (programGraph (childAddress L types) (suc n) ![ctx,seed]))
    (run : D B Γ (programGraph (prependSlot L types) out ![seed,tail,ctx])) :
    D B Γ (consGraph out (suc n) tail) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  let address := slotAddress L types
  have hit : D B Γ (programGraph address (suc n) xs) := by
    apply compositionValue (childAddress L types) ![.projection 2,.projection 0] (suc n) xs ![ctx,seed] found
    exact fun i => Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 0 xs) (fun k => Fin.elim0 k)) i
  have emit := successorBranchElim address (.projection 1) (.composition consCode ![address,.projection 1])
    out n xs hit run
  apply compositionRecover consCode ![address,.projection 1] out xs
    (Fin.cons (suc n) (Fin.cons tail Fin.elim0)) emit
  exact fun i => Fin.cases hit (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) i

theorem exact_OpenContextAddressCons : OpenContextAddressCons := by
  intro L types B α Γ ctx seed source kept value mappedSource mappedKept cell found whole rest
  apply exact_OpenAddressSlotsCons L types B α Γ source seed kept ctx mappedSource _ cell whole
  intro β j Δ prior keep tail prep
  have child := renameInto found j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at child
  have remaining := renameInto rest j Δ keep
  simp only [programRename,binaryInputsRename] at remaining
  have same := valueUnique (addressSlots L types) prior (mappedKept.relabel j)
    ![kept.relabel j,ctx.relabel j] tail remaining
  have cons := prependKnown L types (ctx.relabel j) (seed.relabel j) prior
    (mappedSource.relabel j) (value.relabel j) child prep
  rw [consGraphRename,sucRelabel]
  exact inputsTransport consCode (mappedSource.relabel j)
    (Fin.cons (suc (value.relabel j)) (Fin.cons prior Fin.elim0))
    (Fin.cons (suc (value.relabel j)) (Fin.cons (mappedKept.relabel j) Fin.elim0))
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases same (fun k => Fin.elim0 k)) i) cons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsProofV1.exact_OpenContextAddressCons
