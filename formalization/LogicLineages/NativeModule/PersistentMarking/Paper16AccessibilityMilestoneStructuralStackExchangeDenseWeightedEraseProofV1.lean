module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseFoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseChildQueriesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseCoordinatesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Successful deletion from any actual dense list splits the weighted fold
into the deleted entry and the exact reported physical remainder. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryRecover)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp formulaCases)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalLiteralScratchEraseCoordinatesProof (nilCoordinates)
open NumberedWindowInternalScratchQueryCasesProof (queryCases notRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseCasesProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseScopeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename exchangeImagePairTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev eraseQueries := NumberedWindowInternalLiteralScratchEraseChildQueriesProof.queries

private def queries (weight : Program 1) : Fin 8 → Program 2 := ![
  eraseQueries 0, eraseQueries 1, eraseQueries 2, eraseQueries 3, eraseQueries 4,
  .composition weight (fun _ : Fin 1 => eraseQueries 0),
  .composition (denseArgumentFold weight) (fun _ : Fin 1 => eraseQueries 1),
  .composition (denseArgumentFold weight) (fun _ : Fin 1 => eraseQueries 4)]

private theorem atCons (weight : Program 1)
    (raw h t needle childAcc childBit childRest acc rest total remaining w hw tw denseTail : OTerm α)
    (prior : D B Γ (eraseBelow weight raw))
    (cell : D B Γ (programGraph consCode raw ![h,t]))
    (child : D B Γ (programGraph state childAcc ![t,needle]))
    (coords : D B Γ (codePair childAcc childBit childRest))
    (run : D B Γ (programGraph state acc ![raw,needle]))
    (pair : D B Γ (codePair acc (suc z) rest))
    (sum : D B Γ (unary (denseArgumentFold weight) total raw))
    (residual : D B Γ (unary (denseArgumentFold weight) remaining rest))
    (wt : D B Γ (unary weight w needle))
    (headWeight : D B Γ (unary weight hw h))
    (tailSum : D B Γ (unary (denseArgumentFold weight) tw t))
    (childResidual : D B Γ (unary (denseArgumentFold weight) denseTail childRest)) :
    D B Γ (programGraph denseMeasureMerge total ![w,remaining]) := by
  obtain ⟨flags⟩ := NumberedWindowInternalLiteralScratchEraseFoundProof.actualResult
    t needle childAcc childBit childRest child coords
  let goal := programGraph denseMeasureMerge total ![w,remaining]
  have miss : D B (eqn childBit z :: Γ) goal := by
    let E := eqn childBit z
    let Δ := E :: Γ
    have m {p : Formula α} (h : D B Γ p) : D B Δ p := withHyp h E
    have aligned := headTransport pairing childAcc childBit z (Fin.cons childRest Fin.elim0)
      (⟨.hypothesis List.mem_cons_self⟩ : D B Δ E) (m coords)
    exact exact_WeightedEraseHead weight raw h t needle childAcc childRest acc rest total remaining w
      (m cell) (m child) aligned (m run) (m pair) (m sum) (m residual) (m wt)
  have hit : D B (eqn childBit (suc z) :: Γ) goal := by
    let E := eqn childBit (suc z)
    let Δ := E :: Γ
    have m {p : Formula α} (h : D B Γ p) : D B Δ p := withHyp h E
    have aligned := headTransport pairing childAcc childBit (suc z) (Fin.cons childRest Fin.elim0)
      (⟨.hypothesis List.mem_cons_self⟩ : D B Δ E) (m coords)
    exact exact_WeightedEraseTail weight raw h t needle childAcc childRest acc rest total remaining w hw tw denseTail
      (m prior) (m cell) (m child) aligned (m run) (m pair) (m sum) (m residual) (m wt)
      (m headWeight) (m tailSum) (m childResidual)
  obtain ⟨noneCase⟩ := miss
  obtain ⟨someCase⟩ := hit
  exact ⟨disjunctionElimination (.conjunctionLeft flags) (.implicationIntroduction noneCase)
    (.implicationIntroduction someCase)⟩

private theorem positiveList (weight : Program 1) (raw needle acc rest total remaining w : OTerm α)
    (prior : D B Γ (eraseBelow weight raw))
    (positive : D B Γ (eqn raw z).not)
    (run : D B Γ (programGraph state acc ![raw,needle]))
    (pair : D B Γ (codePair acc (suc z) rest))
    (sum : D B Γ (unary (denseArgumentFold weight) total raw))
    (residual : D B Γ (unary (denseArgumentFold weight) remaining rest))
    (wt : D B Γ (unary weight w needle)) :
    D B Γ (programGraph denseMeasureMerge total ![w,remaining]) := by
  apply queryCases (queries weight) ![raw,needle] _
  intro β j ys Δ keep reports
  let p := raw.relabel j
  let q := needle.relabel j
  let tape : Fin 2 → OTerm β := ![p,q]
  simp only [binaryInputsRename] at reports
  let y : Fin 5 → OTerm β := fun i => ys (Fin.castAdd 3 i)
  have baseRuns (i : Fin 5) : D B Δ (programGraph (eraseQueries i) (y i) tape) := by
    exact Fin.cases (reports 0) (Fin.cases (reports 1) (Fin.cases (reports 2)
      (Fin.cases (reports 3) (Fin.cases (reports 4) (fun k => Fin.elim0 k))))) i
  have pos := exchangeImageFork j Δ keep positive
  simp only [notRename,eqnRelabel,zRelabel] at pos
  obtain ⟨cell,child,coords⟩ := NumberedWindowInternalLiteralScratchEraseChildQueriesProof.recover p q y pos baseRuns
  have head := unaryRecover weight (eraseQueries 0) (ys 5) (y 0) tape (reports 5) (baseRuns 0)
  have tail := unaryRecover (denseArgumentFold weight) (eraseQueries 1) (ys 6) (y 1) tape (reports 6) (baseRuns 1)
  have restored := unaryRecover (denseArgumentFold weight) (eraseQueries 4) (ys 7) (y 4) tape (reports 7) (baseRuns 4)
  have pr := exchangeImageFork j Δ keep prior
  have sr := exchangeImageFork j Δ keep run
  have cp := exchangeImageFork j Δ keep pair
  have rv := exchangeImageFork j Δ keep sum
  have rs := exchangeImageFork j Δ keep residual
  have kw := exchangeImageFork j Δ keep wt
  simp only [eraseBelowRename] at pr
  simp only [codePair,exchangeImageGraphRename,sucRelabel,zRelabel] at cp
  simp only [exchangeImageGraphRename] at sr ⊢
  simp only [exchangeImageUnaryRename] at rv rs kw
  exact atCons weight p (y 0) (y 1) q (y 2) (y 3) (y 4) (acc.relabel j) (rest.relabel j)
    (total.relabel j) (remaining.relabel j) (w.relabel j) (ys 5) (ys 6) (ys 7)
    pr cell child coords sr cp rv rs kw head tail restored

theorem exact_DenseWeightedEraseStep : DenseWeightedEraseStep := by
  intro weight B α Γ raw needle acc rest total remaining w prior run pair sum residual wt
  let Eq := eqn raw z
  apply formulaCases Eq
  · let Δ := Eq :: Γ
    have known : D B Δ Eq := ⟨.hypothesis List.mem_cons_self⟩
    have onZero := exchangeImagePairTape state raw needle z needle acc known
      ⟨ID1Completion.InternalTagArithmeticSupportProof.refl needle⟩ (withHyp run Eq)
    obtain ⟨bad⟩ := nilCoordinates needle acc (suc z) rest onZero (withHyp pair Eq)
    exact ⟨.explosion (sucNeZeroApply (.conjunctionLeft bad))⟩
  · exact positiveList weight raw needle acc rest total remaining w (withHyp prior Eq.not)
      ⟨.hypothesis List.mem_cons_self⟩ (withHyp run Eq.not) (withHyp pair Eq.not) (withHyp sum Eq.not)
      (withHyp residual Eq.not) (withHyp wt Eq.not)

theorem exact_OpenDenseWeightedErase : OpenDenseWeightedErase :=
  exact_DenseWeightedEraseInduction exact_DenseWeightedEraseStep

#print axioms exact_DenseWeightedEraseStep
#print axioms exact_OpenDenseWeightedErase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseProofV1
