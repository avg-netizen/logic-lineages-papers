module

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBinderTransportSyntaxProof

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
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

private theorem termId (t : OTerm α) : t.relabel id = t := by
  rw [termRelabelAsSubst]
  exact termSubstVar t
private theorem formulaId (φ : Formula α) : φ.relabel id = φ := by
  rw [formulaRelabelAsSubst]
  exact formulaSubstVar φ

private theorem slotStepRename (E : Program 4) (Q L : Program 3)
    (numbered extras : Bool) (ctx childTy parentTy h t k fixed front tail value : OTerm α)
    (step : SlotObservationStepAt E Q L B Γ numbered extras ctx childTy parentTy h t k fixed front tail value)
    {β : Type} (j : α → β) (Δ : List (Formula β)) (keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ) :
    SlotObservationStepAt E Q L B Δ numbered extras (ctx.relabel j) (childTy.relabel j) (parentTy.relabel j)
      (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j) (value.relabel j) := by
  intro γ n Θ x y args args' stay
  have keeps (φ : Formula α) (p : φ ∈ Γ) : φ.relabel (n ∘ j) ∈ Θ := by
    simpa only [formulaRelabelComposition] using stay _ (keep φ p)
  simpa only [FirstOrder.Language.Term.relabel_relabel] using step γ (n ∘ j) Θ x y args args' keeps

private theorem slotStepHere (E : Program 4) (Q L : Program 3)
    (numbered extras : Bool) (ctx childTy parentTy h t k fixed front tail value : OTerm α)
    (step : SlotObservationStepAt E Q L B Γ numbered extras ctx childTy parentTy h t k fixed front tail value)
    (x y args args' : OTerm α) :
    D B Γ (acceptEdge E ctx childTy x y) →
    G B Γ sparsePrepend args ![front,rawCons x tail] →
    G B Γ sparsePrepend args' ![front,rawCons y tail] →
    D B Γ (windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args)) →
    G B Γ L value ![ctx,parentTy,slotParent numbered extras h t k fixed args] →
    D B Γ (windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args')) ∧
      G B Γ L value ![ctx,parentTy,slotParent numbered extras h t k fixed args'] := by
  have direct := step α id Γ x y args args' (fun φ p => by simpa only [formulaId] using p)
  simpa only [termId] using direct

set_option maxHeartbeats 900000 in
theorem exact_SlotGraphClassTransport : SlotGraphClassTransport := by
  intro C E s Q L B α Γ numbered extras ctx childTy parentTy h t k fixed front tail seed chosen value args args'
    step source first original chosenClass second
  let M := slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value
  have closed : ClassMotiveStep E B Γ ctx childTy M := by
    intro β j Δ x y keep edge held
    change D B Δ (motiveAt (motiveRename (slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value) j) x) at held
    change D B Δ (motiveAt (motiveRename (slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value) j) y)
    rw [slotMotiveRename,slotMotiveWitness] at held ⊢
    have step1 := slotStepRename E Q L numbered extras ctx childTy parentTy h t k fixed front tail value step j Δ keep
    apply slotObservedCases Q L numbered extras (ctx.relabel j) (parentTy.relabel j) (h.relabel j)
      (t.relabel j) (k.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j) x (value.relabel j) _ held
    intro γ n Θ a stay prep typed least
    rw [slotObservedRename]
    have step2 := slotStepRename E Q L numbered extras (ctx.relabel j) (childTy.relabel j) (parentTy.relabel j)
      (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j)
      (value.relabel j) step1 n Θ stay
    have arc := renameInto edge n Θ stay
    rw [edgeRename] at arc
    apply programCases sparsePrepend ![(front.relabel j).relabel n,rawCons (y.relabel n) ((tail.relabel j).relabel n)] _
    intro δ l Ψ out retain run
    rw [slotObservedRename]
    rw [binaryInputsRename,rawConsRename] at run
    have step3 := slotStepRename E Q L numbered extras ((ctx.relabel j).relabel n) ((childTy.relabel j).relabel n)
      ((parentTy.relabel j).relabel n) ((h.relabel j).relabel n) ((t.relabel j).relabel n)
      ((k.relabel j).relabel n) ((fixed.relabel j).relabel n) ((front.relabel j).relabel n)
      ((tail.relabel j).relabel n) ((value.relabel j).relabel n) step2 l Ψ retain
    have arc' := renameInto arc l Ψ retain
    rw [edgeRename] at arc'
    have prep' := renameInto prep l Ψ retain
    simp only [programRename,binaryInputsRename,rawConsRename] at prep'
    have typed' := renameInto typed l Ψ retain
    rw [windowRename,slotParentRename] at typed'
    have least' := renameInto least l Ψ retain
    rw [programRename,tripleInputsRename,slotParentRename] at least'
    have lifted := slotStepHere E Q L numbered extras (((ctx.relabel j).relabel n).relabel l)
      (((childTy.relabel j).relabel n).relabel l) (((parentTy.relabel j).relabel n).relabel l)
      (((h.relabel j).relabel n).relabel l) (((t.relabel j).relabel n).relabel l)
      (((k.relabel j).relabel n).relabel l) (((fixed.relabel j).relabel n).relabel l)
      (((front.relabel j).relabel n).relabel l) (((tail.relabel j).relabel n).relabel l)
      (((value.relabel j).relabel n).relabel l) step3 ((x.relabel n).relabel l) ((y.relabel n).relabel l)
      (a.relabel l) out arc' prep' run typed' least'
    exact slotObservedIntro Q L numbered extras (((ctx.relabel j).relabel n).relabel l)
      (((parentTy.relabel j).relabel n).relabel l) (((h.relabel j).relabel n).relabel l)
      (((t.relabel j).relabel n).relabel l) (((k.relabel j).relabel n).relabel l)
      (((fixed.relabel j).relabel n).relabel l) (((front.relabel j).relabel n).relabel l)
      (((tail.relabel j).relabel n).relabel l) ((y.relabel n).relabel l)
      (((value.relabel j).relabel n).relabel l) out run lifted.1 lifted.2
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
    have q := inputsTransport Q (suc z)
      ![ctx.relabel j,parentTy.relabel j,slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) a]
      ![ctx.relabel j,parentTy.relabel j,slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) (args'.relabel j)]
      (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases eqParent (fun i => Fin.elim0 i))) i) typed
    have r := inputsTransport L (value.relabel j)
      ![ctx.relabel j,parentTy.relabel j,slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) a]
      ![ctx.relabel j,parentTy.relabel j,slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) (args'.relabel j)]
      (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases eqParent (fun i => Fin.elim0 i))) i) least
    simp only [goal,conjunctionRename,windowRename,programRename,tripleInputsRename,slotParentRename]
    exact andI q r
  exact ⟨andL result,andR result⟩

#print axioms exact_SlotGraphClassTransport
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotGraphClassProofV1
