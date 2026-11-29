module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

/-! Frozen targets SHA-256 `912fe523fe45f56e0e7c521303f6c330c7b1c3c8df6197e55a8cd4b1f0a7176d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename valueUnique)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursionProof (consForward stepCases nilRecover)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (childAddress slotAddress prependSlot addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem childCall (L : Program 3) (types : List Nat) (h t ctx slot : OTerm α)
    (found : D B Γ (programGraph (slotAddress L types) slot ![h,t,ctx])) :
    D B Γ (programGraph (childAddress L types) slot ![ctx,h]) := by
  let xs : Fin 3 → OTerm α := ![h,t,ctx]
  apply compositionRecover (childAddress L types) ![.projection 2,.projection 0] slot xs ![ctx,h] found
  exact fun i => Fin.cases (projectionValue 2 xs)
    (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j)) i

theorem exact_OpenPrependSlotShape : OpenPrependSlotShape := by
  intro L types B α Γ seed tail ctx out goal run missing present
  let P := slotAddress L types
  let next : Program 3 := .composition consCode ![P,.projection 1]
  apply optionGraphCases P ![seed,tail,ctx] goal
  · intro β j Δ keep selected
    rw [tripleInputsRename] at selected
    have original := renameInto run j Δ keep
    simp only [programRename,tripleInputsRename] at original
    let xs : Fin 3 → OTerm β := ![seed.relabel j,tail.relabel j,ctx.relabel j]
    have projection := zeroBranchElim P (.projection 1) next (out.relabel j) xs selected original
    have ident := valueUnique (.projection 1) (out.relabel j) (tail.relabel j) xs projection (projectionValue 1 xs)
    exact missing β j Δ keep (childCall L types (seed.relabel j) (tail.relabel j) (ctx.relabel j) z selected) ident
  · intro β j Δ n keep selected
    rw [tripleInputsRename] at selected
    have original := renameInto run j Δ keep
    simp only [programRename,tripleInputsRename] at original
    let xs : Fin 3 → OTerm β := ![seed.relabel j,tail.relabel j,ctx.relabel j]
    have active := successorBranchElim P (.projection 1) next (out.relabel j) n xs selected original
    have cell : D B Δ (consGraph (out.relabel j) (suc n) (tail.relabel j)) := by
      apply compositionRecover consCode ![P,.projection 1] (out.relabel j)
        xs (Fin.cons (suc n) (Fin.cons (tail.relabel j) Fin.elim0)) active
      exact fun i => Fin.cases selected (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) i
    exact present β j Δ n keep
      (childCall L types (seed.relabel j) (tail.relabel j) (ctx.relabel j) (suc n) selected) cell

theorem exact_OpenAddressSlotsCons : OpenAddressSlotsCons := by
  intro L types B α Γ raw seed tail ctx out goal cell run use
  let base := constantZero 1
  let step := prependSlot L types
  have mapped := consForward base step raw seed tail out ![ctx] cell run
  apply stepCases base step out seed tail ![ctx] goal mapped
  intro β j Δ previous keep prior emitted
  rw [inputsRename] at prior emitted
  exact use β j Δ previous keep prior emitted

theorem exact_AddressSlotsNilRead : AddressSlotsNilRead := by
  intro L types B α Γ ctx out run
  have value := nilRecover (constantZero 1) (prependSlot L types) out ![ctx] run
  exact valueUnique (constantZero 1) out z ![ctx] value (constantZeroValue ![ctx])

#print axioms exact_OpenPrependSlotShape
#print axioms exact_OpenAddressSlotsCons
#print axioms exact_AddressSlotsNilRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
