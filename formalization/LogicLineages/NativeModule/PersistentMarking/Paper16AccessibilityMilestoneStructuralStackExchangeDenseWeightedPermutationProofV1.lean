module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationNilProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof

/-! Actual dense weighted permutation using the current checked count and
erase operations, independently of the historical exchange build roots. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (leftOf rightOf consOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryRecover binaryRecover reconstructPair)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp formulaCases)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (headCode tailCode consCode)
open ID1Completion.InternalListCodecDecompositionSupportProof (reconstructNonzero)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalScratchQueryCasesProof (queryCases notRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationConsProofV1 (exact_WeightedPermutationCons)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationNilProofV1 (exact_WeightedPermutationNil)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationScopeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def leftHead : Program 2 := .composition headCode (fun _ : Fin 1 => .projection 0)
private def leftTail : Program 2 := .composition tailCode (fun _ : Fin 1 => .projection 0)
private def rightErase : Program 2 := .composition state ![.projection 1,leftHead]
private def rightRest : Program 2 := rightOf rightErase
private def queries (weight : Program 1) : Fin 9 → Program 2 := ![
  leftHead,leftTail,rightErase,leftOf rightErase,rightRest,consOf leftHead rightRest,
  .composition weight (fun _ : Fin 1 => leftHead),
  .composition (denseArgumentFold weight) (fun _ : Fin 1 => leftTail),
  .composition (denseArgumentFold weight) (fun _ : Fin 1 => rightRest)]

private theorem withQueries (weight : Program 1) (left right l r : OTerm α) (ys : Fin 9 → OTerm α)
    (prior : D B Γ (weightedPermBelow weight left))
    (positive : D B Γ (eqn left z).not)
    (perm : D B Γ (programGraph permutation (suc z) ![left,right]))
    (ml : D B Γ (unary (denseArgumentFold weight) l left))
    (mr : D B Γ (unary (denseArgumentFold weight) r right))
    (reports : ∀ i, D B Γ (programGraph (queries weight i) (ys i) ![left,right])) :
    D B Γ (eqn l r) := by
  let tape : Fin 2 → OTerm α := ![left,right]
  let h := ys 0
  let t := ys 1
  let acc := ys 2
  let bit := ys 3
  let rest := ys 4
  have hd := unaryRecover headCode (.projection 0) h left tape (reports 0) (projectionValue 0 tape)
  have tl := unaryRecover tailCode (.projection 0) t left tape (reports 1) (projectionValue 0 tape)
  have cell := reconstructNonzero left h t positive hd tl
  have erased := binaryRecover state (.projection 1) leftHead acc right h tape (reports 2)
    (projectionValue 1 tape) (reports 0)
  have flag := unaryRecover ID1Completion.InternalUnpair.left rightErase bit acc tape (reports 3) (reports 2)
  have tail := unaryRecover ID1Completion.InternalUnpair.right rightErase rest acc tape (reports 4) (reports 2)
  have coordinates := reconstructPair acc bit rest flag tail
  have rebuilt := binaryRecover consCode leftHead rightRest (ys 5) h rest tape (reports 5) (reports 0) (reports 4)
  have headWeight := unaryRecover weight leftHead (ys 6) h tape (reports 6) (reports 0)
  have tailWeight := unaryRecover (denseArgumentFold weight) leftTail (ys 7) t tape (reports 7) (reports 1)
  have restWeight := unaryRecover (denseArgumentFold weight) rightRest (ys 8) rest tape (reports 8) (reports 4)
  exact exact_WeightedPermutationCons weight left right h t acc bit rest (ys 5) l r (ys 6) (ys 7) (ys 8)
    prior perm cell erased coordinates rebuilt ml mr headWeight tailWeight restWeight

private theorem nonempty (weight : Program 1) (left right l r : OTerm α)
    (prior : D B Γ (weightedPermBelow weight left))
    (positive : D B Γ (eqn left z).not)
    (perm : D B Γ (programGraph permutation (suc z) ![left,right]))
    (ml : D B Γ (unary (denseArgumentFold weight) l left))
    (mr : D B Γ (unary (denseArgumentFold weight) r right)) :
    D B Γ (eqn l r) := by
  apply queryCases (queries weight) ![left,right] (eqn l r)
  intro β j ys Δ keep reports
  have prev := exchangeImageFork j Δ keep prior
  have pos := exchangeImageFork j Δ keep positive
  have cons := exchangeImageFork j Δ keep perm
  have first := exchangeImageFork j Δ keep ml
  have second := exchangeImageFork j Δ keep mr
  simp only [weightedPermBelowRename] at prev
  simp only [notRename,eqnRelabel,zRelabel] at pos
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at cons
  simp only [exchangeImageUnaryRename] at first second
  simp only [binaryInputsRename] at reports
  rw [eqnRelabel]
  exact withQueries weight (left.relabel j) (right.relabel j) (l.relabel j) (r.relabel j)
    ys prev pos cons first second reports

theorem exact_DenseWeightedPermutationStep : DenseWeightedPermutationStep := by
  intro weight B α Γ left right l r prior perm ml mr
  let E := eqn left z
  apply formulaCases E
  · exact exact_WeightedPermutationNil weight left right l r ⟨.hypothesis List.mem_cons_self⟩
      (withHyp perm E) (withHyp ml E) (withHyp mr E)
  · exact nonempty weight left right l r (withHyp prior E.not) ⟨.hypothesis List.mem_cons_self⟩
      (withHyp perm E.not) (withHyp ml E.not) (withHyp mr E.not)

theorem exact_OpenDenseWeightedPermutation : OpenDenseWeightedPermutation :=
  exact_DenseWeightedPermutationInduction exact_DenseWeightedPermutationStep

theorem exact_OpenDenseArgumentFoldPermutation : OpenDenseArgumentFoldPermutation := by
  intro fallback B α Γ a b l r perm ml mr
  exact exact_OpenDenseWeightedPermutation (denseArgumentWeight fallback) B α Γ a b l r perm ml mr

#print axioms exact_OpenDenseWeightedPermutation
#print axioms exact_OpenDenseArgumentFoldPermutation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationProofV1
