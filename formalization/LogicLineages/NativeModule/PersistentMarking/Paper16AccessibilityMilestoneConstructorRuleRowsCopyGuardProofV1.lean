module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldThinOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl GorbowVerifierNormalization
open NumberedWindowInternalCoverCartesianFoldTargets (flatMap flatGraph)
open NumberedWindowInternalCoverCartesianFoldThinOpenProof (exact_OpenCartesianFoldMember)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (zeroAccept)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem badCopy (p : Program 2) (bag source child block out : OTerm α)
    (test : Nonempty (Derivation B Γ (programGraph zeroTest (suc z) ![out])))
    (found : Nonempty (Derivation B Γ (flatGraph (failedCopyAt p) out bag ![source])))
    (inside : Nonempty (Derivation B Γ (memberGraph bag child)))
    (wrong : Nonempty (Derivation B Γ (programGraph p (suc z) ![child,source]).not))
    (cell : Nonempty (Derivation B Γ (consGraph block z z))) :
    Nonempty (Derivation B Γ (programGraph p (suc z) ![child,source])) := by
  let tape : Fin 2 → OTerm α := ![child,source]
  have failure : Nonempty (Derivation B Γ (programGraph failedCopy block tape)) := by
    apply compositionValue consCode ![constantZero 2,constantZero 2] block tape ![z,z] cell
    intro i
    exact Fin.cases (constantZeroValue tape) (Fin.cases (constantZeroValue tape) (fun j => Fin.elim0 j)) i
  have selected := zeroBranchIntro (normalize p) failedCopy (constantZero 2)
    block tape (normalizeReject p tape wrong) failure
  have inBlock := headMember block z z z cell ⟨refl z⟩
  have inFold := exact_OpenCartesianFoldMember (failedCopyAt p) B α Γ bag child block z out
    ![source] inside selected inBlock found
  have empty : Nonempty (Derivation B Γ (memberGraph z z)) :=
    headTransport scratchMember (suc z) out z ![z] (zeroAccept out test) inFold
  obtain ⟨impossible⟩ := exact_NoScratchNilMember z empty
  exact ⟨Derivation.explosion impossible⟩

private theorem eliminateFailure (p : Program 2) (bag source child : OTerm α)
    (run : Nonempty (Derivation B Γ (programGraph (allCopyRelations p) (suc z) ![bag,source])))
    (inside : Nonempty (Derivation B Γ (memberGraph bag child)))
    (wrong : Nonempty (Derivation B Γ (programGraph p (suc z) ![child,source]).not)) :
    Nonempty (Derivation B Γ (programGraph p (suc z) ![child,source])) := by
  apply programCases consCode ![z,z] (programGraph p (suc z) ![child,source])
  intro β j Δ block keep singleton
  simp only [binaryInputsRename,zRelabel] at singleton
  rw [programRename,binaryInputsRename,sucRelabel,zRelabel]
  let q := source.relabel j
  let a := child.relabel j
  let b := bag.relabel j
  let goal := programGraph p (suc z) ![a,q]
  let fold := flatMap (failedCopyAt p)
  have held := renameInto run j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at held
  have seen := renameInto inside j Δ keep
  rw [graphRename] at seen
  have rejected := renameInto wrong j Δ keep
  change Nonempty (Derivation B Δ ((programGraph p (suc z) ![child,source]).relabel j).not) at rejected
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at rejected
  apply programCases fold ![b,q] goal
  intro γ k Θ out retain picked
  rw [binaryInputsRename] at picked
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  let P := q.relabel k
  let A := a.relabel k
  let S := b.relabel k
  let C := block.relabel k
  have h := renameInto held k Θ retain
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at h
  have checked := compositionRecover zeroTest (fun _ : Fin 1 => fold) (suc z) ![S,P] ![out] h (by
    intro i
    obtain rfl := Fin.eq_zero i
    exact picked)
  have member := renameInto seen k Θ retain
  rw [graphRename] at member
  have stillWrong := renameInto rejected k Θ retain
  change Nonempty (Derivation B Θ ((programGraph p (suc z) ![a,q]).relabel k).not) at stillWrong
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at stillWrong
  have bad := renameInto singleton k Θ retain
  simp only [programRename,binaryInputsRename,zRelabel] at bad
  exact badCopy p S P A C out checked picked member stillWrong bad

theorem exact_OpenCopyGuardMember : OpenCopyGuardMember := by
  intro p B α Γ bag source child held inside
  let hit := programGraph p (suc z) ![child,source]
  apply stationaryCases ⟨excludedMiddle hit⟩
  · exact hyp
  · have wrong : Nonempty (Derivation B (hit.not :: Γ) hit.not) := hyp
    exact eliminateFailure p bag source child (wk held) (wk inside) wrong

#print axioms exact_OpenCopyGuardMember

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1
