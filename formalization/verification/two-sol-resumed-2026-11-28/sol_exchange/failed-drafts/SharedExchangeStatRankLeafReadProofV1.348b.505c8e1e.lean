module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxFallbackDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim zeroBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (optionGraphCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit D)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1 (exact_OpenHeadFrontUnderlying)

attribute [local irreducible] programGraph

private theorem auxAtFour (leaf : Nat → Program 3) :
    leafAtAuxiliary leaf 4 = branch sourceIsAux (leaf 4) (constantZero 3) := rfl

theorem exact_OpenStatRankLeafThroughHead : OpenStatRankLeafThroughHead := by
  intro S K Va Ann Decl U replayBase ranked fabs leaves decorated leaf B α Γ q payload r seen
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let head := headFrontLeaf decorated 4
  let inner := leafAtAuxiliary ranked 4
  have betaPass : leaf 4 = head := by
    simp only [leaf,head,withBetaLeaf,show (4 : Nat) ≠ 6 by decide,if_false]
  have decoratePass : decorated 4 = inner := by
    have a : (4 : Nat) ≠ 0 := by decide
    have b : (4 : Nat) ≠ 1 := by decide
    have c : (4 : Nat) ≠ 2 := by decide
    have d : (4 : Nat) ≠ 3 := by decide
    have f : (4 : Nat) ≠ 5 := by decide
    simp only [decorated,fAbsClosedFrontLeaf,fAbsFrontLeaf,labelFrontLeaf,if_neg a,if_neg b,if_neg f,
      leaves,copyFrontLeaf,selectFrontLeaf,guardedTransparentSelectLeaf,if_neg c,if_neg d,
      fabs,transparentFAbsLeaf,inner,auxAtFour]
  have actual : D B Γ (bit (branch sourceIsAux head (constantZero 3)) xs) := by
    simpa only [xs,auxAtFour,betaPass] using seen
  change D B Γ (bit (leafAtAuxiliary (leafAtAuxiliary ranked) 4) xs)
  rw [auxAtFour]
  let goal := bit (branch sourceIsAux inner (constantZero 3)) xs
  apply optionGraphCases sourceIsAux xs goal
  · intro β j Δ keep zero
    let tape : Fin 3 → OTerm β := fun i => (xs i).relabel j
    have moved := renameInto actual j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at moved
    have live := zeroBranchElim sourceIsAux head (constantZero 3) (suc z) tape zero moved
    have bare := exact_OpenHeadFrontUnderlying decorated 4 B β Δ tape (by decide) live
    have rankedSource : D B Δ (bit inner tape) := by
      simpa only [decoratePass] using bare
    simp only [goal,bit,programRename,sucRelabel,zRelabel]
    exact zeroBranchIntro sourceIsAux inner (constantZero 3) (suc z) tape zero rankedSource
  · intro β j Δ n keep positive
    let tape : Fin 3 → OTerm β := fun i => (xs i).relabel j
    have moved := renameInto actual j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at moved
    have fallback := successorBranchElim sourceIsAux head (constantZero 3) (suc z) n tape positive moved
    obtain ⟨bad⟩ := valueUnique (constantZero 3) (suc z) z tape fallback (constantZeroValue tape)
    exact ⟨.explosion (sucNeZeroApply bad)⟩

#print axioms exact_OpenStatRankLeafThroughHead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1
