module

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBinderTransportSyntaxProof

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotMotiveClosureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

/-! Full real child-class transport of a constructor/list context.
Frozen target920b2c0c76b758756a384abc9bed2da2a557555f789d992b60bdefd8fb0ad1d9. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotGraphClassProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalBinderTransportSyntaxProof (formulaSubstVar termSubstVar)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
  (motiveAt motiveRename ClassMotiveStep)
open Paper16AccessibilityMilestoneCommonTupleClassMotiveProofV1 (exact_OpenClassMotiveTransport)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open Paper16AccessibilityMilestoneCommonTupleConstructorSlotMotiveClosureProofV1 (exact_SlotMotiveClosed)

set_option maxHeartbeats 900000 in
theorem exact_SlotGraphClassTransport : SlotGraphClassTransport := by
  intro C E s Q L B α Γ numbered extras ctx childTy parentTy h t k fixed front tail seed chosen value args args'
    step source first original chosenClass second
  let M := slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value
  have closed : ClassMotiveStep E B Γ ctx childTy M :=
    exact_SlotMotiveClosed E Q L numbered extras ctx childTy parentTy h t k fixed front tail value step
  have initial : D B Γ (motiveAt M seed) := by
    rw [show M = slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value from rfl,slotMotiveWitness]
    exact slotObservedIntro Q L numbered extras ctx parentTy h t k fixed front tail seed value args first source original
  have progressed := exact_OpenClassMotiveTransport C E s B α Γ ctx childTy seed chosen M closed initial chosenClass
  change D B Γ (motiveAt (slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value) chosen) at progressed
  rw [slotMotiveWitness] at progressed
  let goal := windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args') ⊓
    programGraph L value ![ctx,parentTy,slotParent numbered extras h t k fixed args']
  have result : D B Γ goal := by
    apply slotObservedCases Q L numbered extras ctx parentTy h t k fixed front tail chosen value goal progressed
    intro β j Δ a keep prep typed least
    have expected := renameInto second j Δ keep
    simp only [programRename,binaryInputsRename,rawConsRename] at expected
    have eqArgs := valueUnique sparsePrepend a (args'.relabel j)
      ![front.relabel j,rawCons (chosen.relabel j) (tail.relabel j)] prep expected
    have eqParent := slotParentEqual numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j)
      a (args'.relabel j) eqArgs
    let oldInputs : Fin 3 → OTerm β :=
      ![ctx.relabel j,parentTy.relabel j,slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) a]
    let newInputs : Fin 3 → OTerm β :=
      ![ctx.relabel j,parentTy.relabel j,slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) (args'.relabel j)]
    have sameInputs : ∀ i : Fin 3, D B Δ (eqn (oldInputs i) (newInputs i)) := by
      intro i
      exact Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases eqParent (fun i => Fin.elim0 i))) i
    have q : G B Δ Q (suc z) newInputs :=
      inputsTransport Q (suc z) oldInputs newInputs sameInputs typed
    have r : G B Δ L (value.relabel j) newInputs :=
      inputsTransport L (value.relabel j) oldInputs newInputs sameInputs least
    simp only [goal,conjunctionRename,windowRename,programRename,tripleInputsRename,slotParentRename]
    exact andI q r
  exact ⟨andL result,andR result⟩

#print axioms exact_SlotGraphClassTransport
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotGraphClassProofV1
