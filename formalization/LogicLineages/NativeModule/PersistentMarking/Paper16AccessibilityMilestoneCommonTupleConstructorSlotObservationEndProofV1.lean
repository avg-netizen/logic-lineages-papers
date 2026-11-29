module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Original prescribed endpoint of the constructor slot class observation.
Frozen target SHA-256 `920b2c0c76b758756a384abc9bed2da2a557555f789d992b60bdefd8fb0ad1d9`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotObservationEndProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRawTransport)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2 (slotObserved)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
  (slotParentRename slotParentEqual slotObservedCases)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveLast (L : Program 3) (ctx ty actual expected value : OTerm α)
    (same : D B Γ (eqn actual expected)) (held : G B Γ L value ![ctx,ty,actual]) :
    G B Γ L value ![ctx,ty,expected] :=
  inputsTransport L value ![ctx,ty,actual] ![ctx,ty,expected]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases same (fun k => Fin.elim0 k))) i)
    held

private theorem sameArguments {β : Type} (j : α → β) (Δ : List (Formula β))
    (front tail chosen expected : OTerm α) (actual : OTerm β)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (given : G B Γ sparsePrepend expected ![front,rawCons chosen tail])
    (observed : G B Δ sparsePrepend actual ![front.relabel j,rawCons (chosen.relabel j) (tail.relabel j)]) :
    D B Δ (eqn actual (expected.relabel j)) := by
  have other := renameInto given j Δ keep
  simp only [programRename,binaryInputsRename,rawConsRename] at other
  exact valueUnique sparsePrepend actual (expected.relabel j)
    ![front.relabel j,rawCons (chosen.relabel j) (tail.relabel j)] observed other

private theorem endWindow (Q L : Program 3) (numbered extras : Bool)
    (ctx parentTy h t k fixed front tail chosen value args' : OTerm α)
    (held : D B Γ (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail chosen value))
    (emitted : G B Γ sparsePrepend args' ![front,rawCons chosen tail]) :
    D B Γ (windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args')) := by
  let goal := windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args')
  refine slotObservedCases Q L numbered extras ctx parentTy h t k fixed front tail chosen value goal held ?_
  intro β j Δ args keep prep typed _
  let actual := slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) args
  let expected := slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j)
    (args'.relabel j)
  have same : D B Δ (eqn actual expected) :=
    slotParentEqual numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j)
      args (args'.relabel j) (sameArguments j Δ front tail chosen args' args keep emitted prep)
  change D B Δ ((windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args')).relabel j)
  rw [windowRename,slotParentRename]
  exact windowRawTransport Q (ctx.relabel j) (parentTy.relabel j) actual expected same typed

private theorem endLeast (Q L : Program 3) (numbered extras : Bool)
    (ctx parentTy h t k fixed front tail chosen value args' : OTerm α)
    (held : D B Γ (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail chosen value))
    (emitted : G B Γ sparsePrepend args' ![front,rawCons chosen tail]) :
    G B Γ L value ![ctx,parentTy,slotParent numbered extras h t k fixed args'] := by
  let goal := programGraph L value ![ctx,parentTy,slotParent numbered extras h t k fixed args']
  refine slotObservedCases Q L numbered extras ctx parentTy h t k fixed front tail chosen value goal held ?_
  intro β j Δ args keep prep _ least
  let actual := slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) args
  let expected := slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j)
    (args'.relabel j)
  have same : D B Δ (eqn actual expected) :=
    slotParentEqual numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j)
      args (args'.relabel j) (sameArguments j Δ front tail chosen args' args keep emitted prep)
  change D B Δ ((programGraph L value ![ctx,parentTy,slotParent numbered extras h t k fixed args']).relabel j)
  rw [programRename,tripleInputsRename,slotParentRename]
  exact moveLast L (ctx.relabel j) (parentTy.relabel j) actual expected (value.relabel j) same least

theorem exact_SlotObservedEnd (Q L : Program 3) (numbered extras : Bool)
    (ctx parentTy h t k fixed front tail chosen value args' : OTerm α)
    (progressed : D B Γ (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail chosen value))
    (second : G B Γ sparsePrepend args' ![front,rawCons chosen tail]) :
    D B Γ (windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args')) ∧
      G B Γ L value ![ctx,parentTy,slotParent numbered extras h t k fixed args'] :=
  ⟨endWindow Q L numbered extras ctx parentTy h t k fixed front tail chosen value args' progressed second,
    endLeast Q L numbered extras ctx parentTy h t k fixed front tail chosen value args' progressed second⟩

#print axioms exact_SlotObservedEnd

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotObservationEndProofV1
