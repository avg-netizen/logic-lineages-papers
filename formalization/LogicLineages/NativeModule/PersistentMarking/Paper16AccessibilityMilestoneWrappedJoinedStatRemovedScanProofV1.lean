module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldOriginChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldOriginWitnessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Frozen target SHA-256 459b1fd43c9d3de91013d9b62c9ceba60b32f5eb75522ba729db1b353f64fb2b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (rejectOfEqual zeroConstantValue)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalCoverCartesianFoldOriginChecks (exact_OpenCartesianFoldOrigin)
open NumberedWindowInternalCoverCartesianFoldOriginTargets (originBinder originRow blockHit)
open NumberedWindowInternalCoverCartesianFoldOriginWitnessProof (blockMemberOfHit)
open NumberedWindowInternalCoverCartesianFoldTargets (flatMap flatGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1 (exact_OpenCopyGuardMember)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (failedCopy)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk impI exfalso)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem openHit (p : Program 2) (owner child image : OTerm α)
    (present : D B Γ (blockHit (statRemovalBlock p) owner image ![child])) :
    D B Γ (programGraph p (suc z) ![owner,child]) := by
  let xs : Fin 2 → OTerm α := ![owner,child]
  let P := programGraph p (suc z) xs
  apply formulaCases P P hyp
  have fail := normalizeReject p xs (show D B (P.not :: Γ) P.not from hyp)
  have zeroBlock : D B (P.not :: Γ) (programGraph (statRemovalBlock p) z xs) :=
    zeroBranchIntro (normalize p) (constantZero 2) failedCopy z xs fail (zeroConstantValue xs)
  have nilMember := blockMemberOfHit (statRemovalBlock p) owner image z ![child]
    (by
      have inputEq : (Fin.cons owner (![child] : Fin 1 → OTerm α) : Fin 2 → OTerm α) = xs := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
      simpa only [inputEq] using zeroBlock)
    (wk present)
  exact exfalso (exact_NoScratchNilMember image nilMember)

private theorem foundOwner (p : Program 2) (removed child image scratch : OTerm α) (goal : Formula α)
    (flattened : D B Γ (flatGraph (statRemovalBlock p) scratch removed ![child]))
    (member : D B Γ (memberGraph scratch image))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (owner : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (memberGraph (removed.relabel j) owner) →
      D B Δ (programGraph p (suc z) ![owner,child.relabel j]) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  obtain ⟨proof⟩ := exact_OpenCartesianFoldOrigin (statRemovalBlock p) B α Γ removed image scratch ![child]
    flattened member
  let β := α ⊕ Fin 1
  let j : α → β := Sum.inl
  let owner : OTerm β := .var (.inr 0)
  let F := originBinder (statRemovalBlock p) removed image ![child]
  let Δ := F :: Γ.map weaken
  have h : D B Δ F := hyp
  have opened : D B Δ (originRow (statRemovalBlock p) (removed.relabel j) owner (image.relabel j)
      (![child.relabel j] : Fin 1 → OTerm β)) := by
    have params : (fun i : Fin 1 => ((![child] : Fin 1 → OTerm α) i).relabel j) =
        (![child.relabel j] : Fin 1 → OTerm β) := by
      funext i
      obtain rfl := Fin.eq_zero i
      rfl
    simpa only [F,originBinder,params,j,owner] using h
  have result := use β j Δ owner (fun f hf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
    (andL opened) (openHit p owner (child.relabel j) (image.relabel j) (andR opened))
  obtain ⟨result⟩ := result
  exact ⟨Derivation.existentialElimination proof result⟩

set_option maxHeartbeats 900000 in
theorem exact_OpenStatRemovalScan : OpenStatRemovalScan := by
  intro p B α Γ added removed child goal pass childMember use
  have some := exact_OpenCopyGuardMember (someStatRemoved p) B α Γ added removed child pass childMember
  let M := flatMap (statRemovalBlock p)
  apply programCases M ![removed,child] goal
  intro β j Δ scratch keep checked
  rw [binaryInputsRename] at checked
  let c := child.relabel j
  let r := removed.relabel j
  let xs : Fin 2 → OTerm β := ![c,r]
  have selected := renameInto some j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at selected
  have matched : D B Δ (programGraph (statRemovalMatches p) scratch xs) := by
    apply compositionValue M ![.projection 1,.projection 0] scratch xs ![r,c] checked
    exact fun i => Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue 0 xs) (fun e => Fin.elim0 e)) i
  have positive : D B Δ (programGraph ltTest (suc z) ![z,scratch]) := by
    apply compositionRecover ltTest ![constantZero 2,statRemovalMatches p] (suc z) xs ![z,scratch] selected
    exact fun i => Fin.cases (zeroConstantValue xs) (Fin.cases matched (fun e => Fin.elim0 e)) i
  have nonempty : D B Δ (eqn scratch z).not := by
    let bad := eqn scratch z
    have rejected := rejectOfEqual z scratch ((show D B (bad :: Δ) bad from hyp).map symm)
    have clash := valueUnique ltTest (suc z) z ![z,scratch] (wk positive) rejected
    exact impI (clash.map sucNeZeroApply)
  apply exact_OpenScratchNonzeroCases B β Δ scratch (goal.relabel j) nonempty
  intro γ k Ω image tail stay cell
  let update := k ∘ j
  have existing := renameInto checked k Ω stay
  simp only [programRename,binaryInputsRename] at existing
  have flat : D B Ω (flatGraph (statRemovalBlock p) (scratch.relabel k)
      (removed.relabel update) ![child.relabel update]) := by
    have tape : (Fin.cons (removed.relabel update) (![child.relabel update] : Fin 1 → OTerm γ) :
        Fin 2 → OTerm γ) = ![removed.relabel update,child.relabel update] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i
    simpa only [flatGraph,tape,update,Term.relabel_relabel] using existing
  rw [formulaRelabelComposition]
  apply foundOwner p (removed.relabel update) (child.relabel update) image (scratch.relabel k)
    (goal.relabel update) flat (headMember (scratch.relabel k) image tail image cell ⟨refl image⟩)
  intro δ m Ξ owner retain appears relates
  let complete := m ∘ update
  have output := use δ complete Ξ owner (keepTwo (keepTwo keep stay) retain)
    (by simpa only [complete,Term.relabel_relabel] using appears)
    (by simpa only [complete,Term.relabel_relabel] using relates)
  simpa only [complete,formulaRelabelComposition] using output

#print axioms exact_OpenStatRemovalScan

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanProofV1
