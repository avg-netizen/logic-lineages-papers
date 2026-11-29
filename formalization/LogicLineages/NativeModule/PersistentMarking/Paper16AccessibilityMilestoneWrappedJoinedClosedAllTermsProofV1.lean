module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsTargetsV1

/-! Frozen target for the original same-window all-terms closure. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.SourcePresentation
open ID1Completion.InternalAccessibilityRules (carrier membership)
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsTargetsV1

theorem exact_ClosedAllTermsFromJoined : ClosedAllTermsFromJoined := by
  intro S K W A L₀ U c joined typing computed
  let q : OTerm (Empty ⊕ Fin 1) := .var (.inr 0)
  let B := sourceBody A.presentation c
  let domain := carrier A.presentation false c q
  let goal := membership false q
  have source : Nonempty (Derivation B [domain] domain) :=
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  have conclusion : Nonempty (Derivation B [domain] goal) := by
    apply typing (Empty ⊕ Fin 1) [domain] q goal source
    intro τ listed
    let annotation := typedAt (chosenH A.probes W) (formulaType τ) q
    let Γ := [annotation,domain]
    have actual : Nonempty (Derivation B Γ annotation) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have original : Nonempty (Derivation B Γ domain) :=
      ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    exact joined.typedComputableToMember (formulaType τ) _ Γ q actual
      (computed τ listed _ Γ q original actual)
  obtain ⟨proof⟩ := conclusion
  exact ⟨Derivation.universalIntroduction (Derivation.implicationIntroduction proof)⟩

#print axioms exact_ClosedAllTermsFromJoined

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsProofV1
