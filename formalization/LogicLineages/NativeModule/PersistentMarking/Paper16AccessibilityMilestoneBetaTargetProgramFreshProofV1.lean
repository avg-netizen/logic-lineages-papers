module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFreshNeutralBridgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementReinstallTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeAlignmentTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedObjectTargets
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (existsOne)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalProbeTargets (typedAt freshAt witnesses TypedProbeTotal)
open NumberedWindowInternalFreshProbeAlignmentTargets (AlignedCarriersAt)
open NumberedWindowInternalFreshProbeParsedTypedObjectTargets (OpenLiteralParsed)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalControlGraph (programGraph)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH chosenA)
open NumberedWindowInternalLiteralFreshNeutralBridgeProof (exact_OpenGivenLiteralFreshVariable)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (typedRename)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

set_option maxHeartbeats 600000 in
private theorem installedProbeLaws (A : InstalledWindow S K W) (c : Nat) :
    let p := A.probes.applicationGuard
    let H := chosenH A.probes W
    let F := chosenA A.probes
    TypedProbeTotal A.presentation p H F c ∧ OpenLiteralParsed A.probes W ∧
      AlignedCarriersAt A.presentation p H F c := by
  intro p H F
  obtain ⟨_,_,_,_,_,_,_,_,total,parsed,aligned⟩ := A.installed.1
  exact ⟨total c, parsed, aligned c⟩

private theorem probeCases {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (p : Program 3) (H : Program 2) (F : Program 1)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (goal : Formula α)
    (witness : Nonempty (Derivation B Γ (witnesses p H F τ x)))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u t : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (freshAt F (x.relabel j) u)) →
      Nonempty (Derivation B Δ (accepts p (x.relabel j) u t)) →
      Nonempty (Derivation B Δ (goal.relabel j))) :
    Nonempty (Derivation B Γ goal) := by
  let β := α ⊕ Fin 1
  let γ := β ⊕ Fin 1
  let j : α → β := Sum.inl
  let n : β → γ := Sum.inl
  let m := n ∘ j
  let u : OTerm γ := .var (.inl (.inr 0))
  let t : OTerm γ := .var (.inr 0)
  let matrix : Formula γ := freshAt F ((x.relabel j).relabel n) u ⊓
    (accepts p ((x.relabel j).relabel n) u t ⊓ typedAt H τ t)
  let inner : Formula β := existsOne matrix
  let Δ : List (Formula β) := inner :: Γ.map (fun f => f.relabel j)
  let Ω : List (Formula γ) := matrix :: Δ.map (fun f => f.relabel n)
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have stay (f : Formula β) (hf : f ∈ Δ) : f.relabel n ∈ Ω :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f hf)
  have facts : Derivation B Ω matrix := Derivation.hypothesis List.mem_cons_self
  have freshHere : Nonempty (Derivation B Ω (freshAt F ((x.relabel j).relabel n) u)) :=
    ⟨Derivation.conjunctionLeft facts⟩
  have acceptedHere : Nonempty (Derivation B Ω (accepts p ((x.relabel j).relabel n) u t)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight facts)⟩
  obtain ⟨done⟩ := use γ m Ω u t both
    (by simpa only [m,Term.relabel_relabel] using freshHere)
    (by simpa only [m,Term.relabel_relabel] using acceptedHere)
  have scopedGoal : Derivation B Ω ((goal.relabel j).relabel n) := by
    simpa only [m,formulaRelabelComposition] using done
  have hasInner : Derivation B Δ inner := Derivation.hypothesis List.mem_cons_self
  have under : Derivation B Δ (goal.relabel j) :=
    Derivation.existentialElimination hasInner scopedGoal
  obtain ⟨hasOuter⟩ := witness
  exact ⟨Derivation.existentialElimination hasOuter under⟩

theorem exact_FreshSourceApplication (A : InstalledWindow S K W) (c : Nat)
    (guard : A.probes.applicationGuard = windowApp A) :
    FreshSourceApplication A c := by
  intro σ τ α Γ x goal typed use
  let p := A.probes.applicationGuard
  let H := chosenH A.probes W
  let F := chosenA A.probes
  obtain ⟨total,parsed,aligned⟩ := installedProbeLaws A c
  apply probeCases p H F τ x goal (total σ τ α Γ x typed)
  intro β j Δ u t keep given checked
  have typed₁ : D A.presentation c Δ (typedAt H (.arrow σ τ) (x.relabel j)) := by
    simpa only [H,typedRename] using renameInto typed j Δ keep
  have free := exact_OpenGivenLiteralFreshVariable A.probes W parsed σ τ
    A.presentation c β Δ (x.relabel j) u typed₁ given
  obtain ⟨paid⟩ := aligned σ τ β Δ (x.relabel j) u typed₁ given
  have held : D A.presentation c Δ (carrier A.presentation false c u) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight paid)⟩
  have app : D A.presentation c Δ (accepts (windowApp A) (x.relabel j) u t) := by
    rw [← guard]
    exact checked
  exact use β j Δ u t keep given held free app

#print axioms exact_FreshSourceApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1
