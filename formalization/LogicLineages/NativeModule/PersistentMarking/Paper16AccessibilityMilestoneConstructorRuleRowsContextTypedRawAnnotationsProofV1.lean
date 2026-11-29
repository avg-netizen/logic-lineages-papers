module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof (outputTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename rawConsRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1 (exact_OpenTypedFocusPair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem annotationsAgree (Ann : Program 1) (slot : Nat)
    (q w r a b ta tb : OTerm α)
    (left : D B Γ (unary Ann ta a)) (right : D B Γ (unary Ann tb b))
    (held : D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q,w,r])) :
    D B Γ (eqn ta tb) := by
  apply programCompositionCases (typedFocus Ann) ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
    (rawCons a b) ![q,w,r] (eqn ta tb) held
  intro β j fields Δ keep pair _
  have left' := renameInto left j Δ keep
  have right' := renameInto right j Δ keep
  rw [unaryRename] at left' right'
  rw [rawConsRename] at pair
  rw [eqnRelabel]
  exact ((exact_OpenTypedFocusPair Ann B β Δ fields (a.relabel j) (b.relabel j)
    (ta.relabel j) (tb.relabel j) left' right').mpr pair).2

theorem exact_OpenTypedPairedAnnotation : OpenTypedPairedAnnotation := by
  intro Ann slot B α Γ q w r a b goal held use
  apply programCases Ann ![a] goal
  intro β j Δ ta keep first
  rw [inputsRename] at first
  apply programCases Ann ![b.relabel j] (goal.relabel j)
  intro γ k Ω tb stay second
  rw [inputsRename] at second
  let m := k ∘ j
  have retained (f : Formula α) (mem : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f mem)
  have aType : D B Ω (unary Ann (ta.relabel k) (a.relabel m)) := by
    have d := renameInto first k Ω stay
    simpa only [unary,programRename,inputsRename,Term.relabel_relabel,m] using d
  have bType : D B Ω (unary Ann tb (b.relabel m)) := by
    simpa only [unary,Term.relabel_relabel,m] using second
  have pair := renameInto held m Ω retained
  simp only [programRename,rawConsRename,NumberedWindowInternalSparseFieldParserOpenSyntaxProof.tripleInputsRename] at pair
  have equal := annotationsAgree Ann slot (q.relabel m) (w.relabel m) (r.relabel m)
    (a.relabel m) (b.relabel m) (ta.relabel k) tb aType bType pair
  obtain ⟨types⟩ := equal
  have targetType : D B Ω (unary Ann (ta.relabel k) (b.relabel m)) :=
    outputTransport Ann tb (ta.relabel k) ![b.relabel m] ⟨symm types⟩ bType
  have result := use γ m Ω (ta.relabel k) retained aType targetType
  simpa only [m,formulaRelabelComposition] using result

#print axioms exact_OpenTypedPairedAnnotation
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1
