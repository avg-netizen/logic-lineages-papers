module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFreshNeutralBridgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementReinstallTargets
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (existsOne)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalProbeTargets (typedAt freshAt witnesses)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH chosenA)
open NumberedWindowInternalLiteralFreshNeutralBridgeProof (exact_OpenGivenLiteralFreshVariable)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (typedRename)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

theorem exact_FreshSourceApplication (A : InstalledWindow S K W) (c : Nat)
    (guard : A.probes.applicationGuard = windowApp A) :
    FreshSourceApplication A c := by
  intro σ τ α Γ x goal typed use
  let B := sourceBody A.presentation c
  let p := A.probes.applicationGuard
  let H := chosenH A.probes W
  let F := chosenA A.probes
  obtain ⟨_,_,_,_,_,_,_,_,total,parsed,aligned⟩ := A.installed.1
  have witness : D A.presentation c Γ (witnesses p H F τ x) := total c σ τ α Γ x typed
  let β := α ⊕ Fin 1
  let γ := β ⊕ Fin 1
  let j : α → β := Sum.inl
  let n : β → γ := Sum.inl
  let m := n ∘ j
  let x₁ := x.relabel j
  let u₁ : OTerm β := .var (.inr 0)
  let u : OTerm γ := u₁.relabel n
  let t : OTerm γ := .var (.inr 0)
  let matrix := freshAt F (x₁.relabel n) u ⊓
    (accepts p (x₁.relabel n) u t ⊓ typedAt H τ t)
  let inner := existsOne matrix
  let Δ := inner :: Γ.map (fun f => f.relabel j)
  let Ω := matrix :: Δ.map (fun f => f.relabel n)
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have stay (f : Formula β) (hf : f ∈ Δ) : f.relabel n ∈ Ω :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f hf)
  have facts : Derivation B Ω matrix := Derivation.hypothesis List.mem_cons_self
  have occurring : D A.presentation c Ω (freshAt F (x.relabel m) u) :=
    ⟨Derivation.conjunctionLeft facts⟩
  have typed₁ : D A.presentation c Ω (typedAt H (.arrow σ τ) (x.relabel m)) := by
    simpa only [H,typedRename] using renameInto typed m Ω both
  have fresh := exact_OpenGivenLiteralFreshVariable A.probes W parsed σ τ
    A.presentation c γ Ω (x.relabel m) u typed₁ occurring
  obtain ⟨paid⟩ := aligned c σ τ γ Ω (x.relabel m) u typed₁ occurring
  have held : D A.presentation c Ω (carrier A.presentation false c u) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight paid)⟩
  have app : D A.presentation c Ω (accepts (windowApp A) (x.relabel m) u t) := by
    rw [← guard]
    exact ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight facts)⟩
  obtain ⟨done⟩ := use γ m Ω u t both occurring held fresh app
  have scopedGoal : Derivation B Ω ((goal.relabel j).relabel n) := by
    simpa only [m,formulaRelabelComposition] using done
  have hasInner : Derivation B Δ inner := Derivation.hypothesis List.mem_cons_self
  have under : Derivation B Δ (goal.relabel j) :=
    Derivation.existentialElimination hasInner scopedGoal
  obtain ⟨hasOuter⟩ := witness
  exact ⟨Derivation.existentialElimination hasOuter under⟩

#print axioms exact_FreshSourceApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1
