module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldOriginChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphProof (zeroTestAtZero)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecDecompositionSupportProof (reconstructNonzero nonzeroRename)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl GorbowVerifierNormalization
open NumberedWindowInternalCoverCartesianFoldTargets (flatMap flatGraph)
open NumberedWindowInternalCoverCartesianFoldOriginChecks (exact_OpenCartesianFoldOrigin)
open NumberedWindowInternalCoverCartesianFoldOriginTargets (blockCall blockSelectors blockHit testsBlock originBinder originRow hasOrigin)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations failedCopy failedCopyAt)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR wk hyp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveChecks (p : Program 2) (bag source : OTerm α)
    (held : MemberChecks p B Γ bag source) {β : Type} (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    MemberChecks p B Δ (bag.relabel j) (source.relabel j) := by
  intro γ k Θ child retain belongs
  have found : Nonempty (Derivation B Θ (memberGraph (bag.relabel (k ∘ j)) child)) := by
    simpa only [Term.relabel_relabel] using belongs
  simpa only [Term.relabel_relabel] using held γ (k ∘ j) Θ child (keepThrough j k keep retain) found

private theorem emptyBlock (p : Program 2) (a image x : OTerm α)
    (checked : Nonempty (Derivation B Γ (programGraph p (suc z) ![a,x])))
    (hit : Nonempty (Derivation B Γ (blockHit (failedCopyAt p) a image ![x]))) :
    Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  have noBlock : Nonempty (Derivation B Γ (programGraph (failedCopyAt p) z ![a,x])) :=
    successorBranchIntro (normalize p) failedCopy (constantZero 2) z z ![a,x]
      (normalizeAccept p ![a,x] checked) (constantZeroValue ![a,x])
  let tape : Fin 3 → OTerm α := ![a,image,x]
  have block : Nonempty (Derivation B Γ (programGraph (blockCall (failedCopyAt p)) z tape)) := by
    unfold blockCall
    apply compositionValue (failedCopyAt p) blockSelectors z tape ![a,x] noBlock
    intro i
    exact Fin.cases (projectionValue 0 tape) (Fin.cases (projectionValue 2 tape) (fun k => Fin.elim0 k)) i
  have inNil : Nonempty (Derivation B Γ (memberGraph z image)) := by
    apply compositionRecover scratchMember ![blockCall (failedCopyAt p),.projection 1]
      (suc z) tape ![z,image] hit
    intro i
    exact Fin.cases block (Fin.cases (projectionValue 1 tape) (fun k => Fin.elim0 k)) i
  exact exact_NoScratchNilMember image inNil

private theorem impossibleMember (p : Program 2) (bag source out key : OTerm α)
    (held : MemberChecks p B Γ bag source)
    (computed : Nonempty (Derivation B Γ (flatGraph (failedCopyAt p) out bag ![source])))
    (seen : Nonempty (Derivation B Γ (memberGraph out key))) :
    Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  obtain ⟨parent⟩ := exact_OpenCartesianFoldOrigin (failedCopyAt p) B α Γ bag key out ![source]
    computed seen
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let row := originBinder (failedCopyAt p) bag key ![source]
  let Δ := row :: Γ.map weaken
  have keep (f : Formula α) (found : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem row (List.mem_map.mpr ⟨f,found,rfl⟩)
  have pair : Nonempty (Derivation B Δ row) := hyp
  change Nonempty (Derivation B Δ (originRow (failedCopyAt p) (bag.relabel j) a (key.relabel j)
    (fun k => ((![source] : Fin 1 → OTerm α) k).relabel j))) at pair
  rw [inputsRename] at pair
  have checked := held (α ⊕ Fin 1) j Δ a keep (andL pair)
  obtain ⟨bad⟩ := emptyBlock p a (key.relabel j) (source.relabel j) checked (andR pair)
  exact ⟨Derivation.existentialElimination parent bad⟩

private theorem impossibleNonzero (p : Program 2) (bag source out : OTerm α)
    (held : MemberChecks p B Γ bag source)
    (computed : Nonempty (Derivation B Γ (flatGraph (failedCopyAt p) out bag ![source])))
    (positive : Nonempty (Derivation B Γ (eqn out z).not)) :
    Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  apply programCases headCode ![out] (⊥ : Formula α)
  intro β j Δ a keep head
  rw [inputsRename] at head
  let w := out.relabel j
  let x := source.relabel j
  let c := bag.relabel j
  have first := moveChecks p bag source held j Δ keep
  have nonzero := renameInto positive j Δ keep
  rw [nonzeroRename] at nonzero
  have got := renameInto computed j Δ keep
  change Nonempty (Derivation B Δ ((programGraph (flatMap (failedCopyAt p)) out ![bag,source]).relabel j)) at got
  simp only [programRename,binaryInputsRename] at got
  change Nonempty (Derivation B Δ (⊥ : Formula β))
  apply programCases tailCode ![w] (⊥ : Formula β)
  intro γ k Θ rest retain tail
  rw [inputsRename] at tail
  have head' := moveReport k Θ retain headCode a w head
  have pos' := renameInto nonzero k Θ retain
  rw [nonzeroRename] at pos'
  have actual := reconstructNonzero (w.relabel k) (a.relabel k) rest pos' head' tail
  have read := renameInto got k Θ retain
  simp only [programRename,binaryInputsRename] at read
  have found := headMember (w.relabel k) (a.relabel k) rest (a.relabel k) actual ⟨refl _⟩
  exact impossibleMember p (c.relabel k) (x.relabel k) (w.relabel k) (a.relabel k)
    (moveChecks p c x first k Θ retain) read found

theorem exact_OpenCopyGuardIntro : OpenCopyGuardIntro := by
  intro p B α Γ bag source held
  let fold := flatMap (failedCopyAt p)
  let goal := programGraph (allCopyRelations p) (suc z) ![bag,source]
  apply programCases fold ![bag,source] goal
  intro β j Δ out keep computed
  rw [binaryInputsRename] at computed
  let xs : Fin 2 → OTerm β := ![bag.relabel j,source.relabel j]
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  apply stationaryCases ⟨excludedMiddle (eqn out z)⟩
  · have zero : Nonempty (Derivation B (eqn out z :: Δ) (eqn out z)) := hyp
    apply compositionValue zeroTest (fun _ : Fin 1 => fold) (suc z) xs ![out] (zeroTestAtZero out zero)
    intro i
    obtain rfl := Fin.eq_zero i
    exact wk computed
  · have no : Nonempty (Derivation B ((eqn out z).not :: Δ) (eqn out z).not) := hyp
    have keep' (f : Formula α) (found : f ∈ Γ) : f.relabel j ∈ (eqn out z).not :: Δ :=
      List.mem_cons_of_mem _ (keep f found)
    obtain ⟨bad⟩ := impossibleNonzero p (bag.relabel j) (source.relabel j) out
      (moveChecks p bag source held j _ keep') (wk computed) no
    exact ⟨Derivation.explosion bad⟩

#print axioms exact_OpenCopyGuardIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1
