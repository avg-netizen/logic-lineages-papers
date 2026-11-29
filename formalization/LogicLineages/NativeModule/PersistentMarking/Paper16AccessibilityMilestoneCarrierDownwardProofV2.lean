module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.PersistentMarking.NumberedWindowTypeApplicationRuleChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Proof of the frozen `CarrierDownwardFromMatching`
(`Paper16AccessibilityMilestoneCarrierDownwardTargetsV2`; Fable C, 28 November 2026): induction
on the type. Ground: the successor closure of the accessibility predicate. Arrow: arrow
introduction; the accepted application of the later function is matched by one of the earlier
function (`CarrierMatching`), computable by arrow elimination; its result is a carrier
(`applicationOutput`), so the hypothesis at the codomain applies along the returned path. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowTypeApplicationRuleChecks
  (exact_ApplicationElimination exact_ApplicationIntroduction)
open NumberedWindowInternalDownwardTargets (matched)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2 (renamed)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (edgeRename')
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The arrow step at one accepted application of the later function. -/
theorem transfer (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (joined : JoinedAt A L₀ U c) (matching : CarrierMatching A c)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    (ih : ∀ (β : Type) (Δ : List (Formula β)) (x y : OTerm β),
      D A.presentation c Δ (carrierOn A c x) →
      D A.presentation c Δ (formula (windowApp A) τ x) →
      D A.presentation c Δ (edge A.presentation false c x y) →
      D A.presentation c Δ (formula (windowApp A) τ y))
    {α : Type} {Γ : List (Formula α)} (f g u v : OTerm α)
    (kf : D A.presentation c Γ (carrierOn A c f))
    (hf : D A.presentation c Γ (formula (windowApp A) (.arrow σ τ) f))
    (hr : D A.presentation c Γ (edge A.presentation false c f g))
    (ha : D A.presentation c Γ (accepts (windowApp A) g u v))
    (hu : D A.presentation c Γ (formula (windowApp A) σ u)) :
    D A.presentation c Γ (formula (windowApp A) τ v) := by
  obtain ⟨existsEarlier⟩ := matching α Γ f g u v kf hr ha
  let w : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let Acc := accepts (windowApp A) (f.relabel Sum.inl) (u.relabel Sum.inl) w ⊓
    edge A.presentation false c w (v.relabel Sum.inl)
  let Δ := Acc :: Γ.map weaken
  have includeΓ (a : Formula α) (ha : a ∈ Γ) : a.relabel Sum.inl ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hf' := renamed hf Sum.inl Δ includeΓ (computableRename _ _ _ _)
  have hu' := renamed hu Sum.inl Δ includeΓ (computableRename _ _ _ _)
  have pair : D A.presentation c Δ Acc := hyp
  have hEarlier := exact_ApplicationElimination (sourceBody A.presentation c) (windowApp A) σ τ
    _ Δ _ _ w hf' (andL pair) hu'
  have kw := (joined.applicationOutput _ Δ _ _ w (andL pair)).1
  obtain ⟨later⟩ := ih _ Δ w (v.relabel Sum.inl) kw hEarlier (andR pair)
  apply Nonempty.intro
  apply Derivation.existentialElimination existsEarlier
  change Derivation _ Δ ((formula (windowApp A) τ v).relabel Sum.inl)
  rw [computableRename]
  exact later

theorem exact_CarrierDownwardFromMatching : CarrierDownwardFromMatching := by
  intro S K W A L₀ U c joined matching τ
  induction τ with
  | ground =>
    intro α Γ f g _ hf hr
    exact ID1Completion.InternalAccessibilityRulesProof.actualOriginalSuccessorClosure
      A.presentation false c α Γ f g hf hr
  | arrow σ τ _ ih =>
    intro α Γ f g kf hf hr
    apply exact_ApplicationIntroduction (sourceBody A.presentation c) (windowApp A) σ τ α Γ g
    let j₁ : α → α ⊕ Fin 1 := Sum.inl
    let j₂ : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 1 := Sum.inl
    let j : α → (α ⊕ Fin 1) ⊕ Fin 1 := j₂ ∘ j₁
    let u : OTerm ((α ⊕ Fin 1) ⊕ Fin 1) := .var (.inl (.inr 0))
    let v : OTerm ((α ⊕ Fin 1) ⊕ Fin 1) := .var (.inr 0)
    let Acc := accepts (windowApp A) (g.relabel j) u v
    let Cu := formula (windowApp A) σ u
    let Δ := Cu :: Acc :: (Γ.map weaken).map weaken
    change D A.presentation c Δ (formula (windowApp A) τ v)
    have keep (a : Formula α) (ha : a ∈ Γ) : a.relabel j ∈ Δ := by
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      rw [← formulaRelabelComposition j₁ j₂]
      apply List.mem_map.mpr
      exact ⟨weaken a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
    exact transfer A L₀ U c joined matching σ τ ih (f.relabel j) (g.relabel j) u v
      (renamed kf j Δ keep (carrierRename _ _ _ _ _))
      (renamed hf j Δ keep (computableRename _ _ _ _))
      (renamed hr j Δ keep (edgeRename' _ _ _ _ _ _))
      ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      ⟨Derivation.hypothesis List.mem_cons_self⟩

#print axioms exact_CarrierDownwardFromMatching

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardProofV2
