module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInterchangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseBranchResidualProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseZeroIdentityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseZeroKeepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof

/-! The actual successful erase either selects the head or leaves it in the
residual list. Its weighted fold obeys the same two physical branches. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp formulaCases)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalLiteralScratchEraseBranchResidualProof (headRemoved tailRemoved)
open NumberedWindowInternalLiteralScratchEraseZeroIdentityProof (exactZeroIdentity)
open NumberedWindowInternalLiteralScratchEraseZeroKeepProof (keepSame)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1 (exact_DenseArgumentFoldConsRecover)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInterchangeProofV1 (exact_OpenDenseMeasureInterchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseScopeProofV1 (exact_SmallerDenseWeightedErase)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_WeightedEraseHead (weight : Program 1)
    (raw h t needle childAcc childRest acc rest total remaining w : OTerm α)
    (cell : D B Γ (programGraph consCode raw ![h,t]))
    (child : D B Γ (programGraph state childAcc ![t,needle]))
    (childPair : D B Γ (codePair childAcc z childRest))
    (run : D B Γ (programGraph state acc ![raw,needle]))
    (pair : D B Γ (codePair acc (suc z) rest))
    (sum : D B Γ (unary (denseArgumentFold weight) total raw))
    (residual : D B Γ (unary (denseArgumentFold weight) remaining rest))
    (weightReport : D B Γ (unary weight w needle)) :
    D B Γ (programGraph denseMeasureMerge total ![w,remaining]) := by
  let P := eqn h needle
  have unmodified := exactZeroIdentity t needle childAcc z childRest child childPair
    ⟨ID1Completion.InternalTagArithmeticSupportProof.refl z⟩
  apply formulaCases P
  · let Δ := P :: Γ
    have m {p : Formula α} (h : D B Γ p) : D B Δ p := withHyp h P
    have same : Derivation B Δ P := .hypothesis List.mem_cons_self
    obtain ⟨checked⟩ := headRemoved raw h t needle childAcc childRest acc (suc z) rest
      (m cell) (m child) (m childPair) ⟨same⟩ (m run) (m pair)
    obtain ⟨stays⟩ := m unmodified
    have retape := exchangeImageUnaryTape (denseArgumentFold weight) rest t remaining
      ⟨trans (.conjunctionRight checked) stays⟩ (m residual)
    have hWeight := exchangeImageUnaryTape weight needle h w ⟨symm same⟩ (m weightReport)
    exact exact_DenseArgumentFoldConsRecover weight raw h t w remaining total (m cell) hWeight retape (m sum)
  · let Δ := P.not :: Γ
    have m {p : Formula α} (h : D B Γ p) : D B Δ p := withHyp h P.not
    obtain ⟨impossible⟩ := keepSame raw h t needle childAcc childRest acc (suc z) rest
      (m cell) (m child) (m childPair) (m unmodified) ⟨.hypothesis List.mem_cons_self⟩ (m run) (m pair)
    exact ⟨.explosion (sucNeZeroApply (.conjunctionLeft impossible))⟩

private theorem completeSwap (h w t tw rem total : OTerm α)
    (tail : D B Γ (programGraph denseMeasureMerge tw ![w,t]))
    (remainder : D B Γ (programGraph denseMeasureMerge rem ![h,t]))
    (sum : D B Γ (programGraph denseMeasureMerge total ![h,tw])) :
    D B Γ (programGraph denseMeasureMerge total ![w,rem]) := by
  apply programCases denseMeasureMerge ![w,rem] _
  intro β j Δ out keep graph
  have t' := exchangeImageFork j Δ keep tail
  have r' := exchangeImageFork j Δ keep remainder
  have s' := exchangeImageFork j Δ keep sum
  simp only [exchangeImageGraphRename] at t' r' s' ⊢
  simp only [binaryInputsRename] at graph
  have same := exact_OpenDenseMeasureInterchange (h.relabel j) (w.relabel j) (t.relabel j)
    (tw.relabel j) (rem.relabel j) (total.relabel j) out t' r' s' graph
  exact outputTransport denseMeasureMerge out (total.relabel j) ![w.relabel j,rem.relabel j] (same.map symm) graph

theorem exact_WeightedEraseTail (weight : Program 1)
    (raw h t needle childAcc childRest acc rest total remaining w hw tw denseTail : OTerm α)
    (prior : D B Γ (eraseBelow weight raw))
    (cell : D B Γ (programGraph consCode raw ![h,t]))
    (child : D B Γ (programGraph state childAcc ![t,needle]))
    (childPair : D B Γ (codePair childAcc (suc z) childRest))
    (run : D B Γ (programGraph state acc ![raw,needle]))
    (pair : D B Γ (codePair acc (suc z) rest))
    (sum : D B Γ (unary (denseArgumentFold weight) total raw))
    (residual : D B Γ (unary (denseArgumentFold weight) remaining rest))
    (weightReport : D B Γ (unary weight w needle))
    (headWeight : D B Γ (unary weight hw h))
    (tailSum : D B Γ (unary (denseArgumentFold weight) tw t))
    (childResidual : D B Γ (unary (denseArgumentFold weight) denseTail childRest)) :
    D B Γ (programGraph denseMeasureMerge total ![w,remaining]) := by
  obtain ⟨physical⟩ := tailRemoved raw h t needle childAcc childRest acc (suc z) rest cell child childPair run pair
  have lower := consTailDescent raw h t cell
  have split := exact_SmallerDenseWeightedErase weight t raw needle childAcc childRest tw denseTail w
    prior lower child childPair tailSum childResidual weightReport
  have retape := exact_DenseArgumentFoldConsRecover weight rest h childRest hw denseTail remaining
    ⟨.conjunctionRight physical⟩ headWeight childResidual residual
  have original := exact_DenseArgumentFoldConsRecover weight raw h t hw tw total cell headWeight tailSum sum
  exact completeSwap hw w denseTail tw remaining total split retape original

#print axioms exact_WeightedEraseHead
#print axioms exact_WeightedEraseTail

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseCasesProofV1
