module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldThinOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Frozen target SHA-256 769c35c4ddc607f036e7291b4b3c7e3fa410e0ebd700839b0e98a743e75ec88b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (leftZero)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue headTransport programRename projectionValue zeroSuccessorCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfGap zeroConstantValue)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalCoverCartesianFoldTargets (flatMap flatGraph)
open NumberedWindowInternalCoverCartesianFoldThinOpenProof (exact_OpenCartesianFoldMember)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1 (exact_OpenCopyGuardIntro)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (failedCopy)
open Paper16AccessibilityMilestoneSharedExchangeStatScanIntroTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk exfalso)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1
  (statRemovalBlock statRemovalMatches someStatRemoved)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem nonemptyLess (scratch : OTerm α)
    (member : D B Γ (memberGraph scratch z)) :
    D B Γ (programGraph ltTest (suc z) ![z,scratch]) := by
  let goal := programGraph ltTest (suc z) ![z,scratch]
  apply zeroSuccessorCases Γ scratch goal
  · have empty : D B (eqn scratch z :: Γ) (memberGraph z z) :=
      headTransport scratchMember (suc z) scratch z ![z] hyp (wk member)
    exact exfalso (exact_NoScratchNilMember z empty)
  · intro β j Δ prior keep equal
    simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
    exact acceptOfGap z (scratch.relabel j) prior
      (equal.map (fun h => trans (leftZero (suc prior)) (symm h)))

private theorem selectedBlock (p : Program 2) (owner child block : OTerm α)
    (accepted : D B Γ (programGraph p (suc z) ![owner,child]))
    (cell : D B Γ (consGraph block z z)) :
    D B Γ (programGraph (statRemovalBlock p) block ![owner,child]) := by
  let tape : Fin 2 → OTerm α := ![owner,child]
  have contribution : D B Γ (programGraph failedCopy block tape) := by
    apply compositionValue consCode ![constantZero 2,constantZero 2] block tape ![z,z] cell
    exact fun i => Fin.cases (zeroConstantValue tape)
      (Fin.cases (zeroConstantValue tape) (fun k => Fin.elim0 k)) i
  exact successorBranchIntro (normalize p) (constantZero 2) failedCopy block z tape
    (normalizeAccept p tape accepted) contribution

private theorem ownsMatch (p : Program 2) (removed owner child block : OTerm α)
    (member : D B Γ (memberGraph removed owner))
    (accepted : D B Γ (programGraph p (suc z) ![owner,child]))
    (cell : D B Γ (consGraph block z z)) :
    D B Γ (programGraph (someStatRemoved p) (suc z) ![child,removed]) := by
  let F := flatMap (statRemovalBlock p)
  let goal := programGraph (someStatRemoved p) (suc z) ![child,removed]
  apply programCases F ![removed,child] goal
  intro β j Δ scratch keep run
  rw [binaryInputsRename] at run
  let a := child.relabel j
  let b := owner.relabel j
  let rs := removed.relabel j
  let image := block.relabel j
  let xs : Fin 2 → OTerm β := ![a,rs]
  have hit := renameInto member j Δ keep
  rw [graphRename] at hit
  have pair := renameInto accepted j Δ keep
  rw [programRename,binaryInputsRename,sucRelabel,zRelabel] at pair
  have singleton := renameInto cell j Δ keep
  rw [consGraphRename,zRelabel] at singleton
  have flat : D B Δ (flatGraph (statRemovalBlock p) scratch rs ![a]) := run
  have appears := exact_OpenCartesianFoldMember (statRemovalBlock p) B β Δ rs b image z
    scratch ![a] hit (selectedBlock p b a image pair singleton)
    (headMember image z z z singleton ⟨refl z⟩) flat
  have folded : D B Δ (programGraph (statRemovalMatches p) scratch xs) := by
    apply compositionValue F ![.projection 1,.projection 0] scratch xs ![rs,a] run
    exact fun i => Fin.cases (projectionValue 1 xs)
      (Fin.cases (projectionValue 0 xs) (fun k => Fin.elim0 k)) i
  have some : D B Δ (programGraph (someStatRemoved p) (suc z) xs) := by
    apply compositionValue ltTest ![constantZero 2,statRemovalMatches p] (suc z) xs ![z,scratch]
      (nonemptyLess scratch appears)
    exact fun i => Fin.cases (zeroConstantValue xs) (Fin.cases folded (fun k => Fin.elim0 k)) i
  simpa only [goal,xs,a,rs,programRename,binaryInputsRename,sucRelabel,zRelabel] using some

theorem exact_OpenSomeStatRemovedIntro : OpenSomeStatRemovedIntro := by
  intro p B α Γ removed owner child member accepted
  let goal := programGraph (someStatRemoved p) (suc z) ![child,removed]
  apply programCases consCode ![z,z] goal
  intro β j Δ block keep cell
  rw [binaryInputsRename,zRelabel] at cell
  have memberAt := renameInto member j Δ keep
  rw [graphRename] at memberAt
  have acceptedAt := renameInto accepted j Δ keep
  rw [programRename,binaryInputsRename,sucRelabel,zRelabel] at acceptedAt
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  exact ownsMatch p (removed.relabel j) (owner.relabel j) (child.relabel j) block
    memberAt acceptedAt cell

theorem exact_OpenAllStatRemovedIntro : OpenAllStatRemovedIntro := by
  intro p B α Γ added removed each
  exact exact_OpenCopyGuardIntro (someStatRemoved p) B α Γ added removed each

#print axioms exact_OpenSomeStatRemovedIntro
#print axioms exact_OpenAllStatRemovedIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroProofV1
