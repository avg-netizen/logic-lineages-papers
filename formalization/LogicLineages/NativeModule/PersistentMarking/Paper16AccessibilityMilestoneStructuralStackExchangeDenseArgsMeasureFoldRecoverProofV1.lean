module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Recover the physical cons merge from its same actual head and tail. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1 (exact_DenseArgumentFoldCons)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_DenseArgumentFoldConsRecover (weight : Program 1) (q h t hm tm result : OTerm α)
    (cell : D B Γ (programGraph consCode q ![h,t]))
    (head : D B Γ (unary weight hm h))
    (tail : D B Γ (unary (denseArgumentFold weight) tm t))
    (fold : D B Γ (unary (denseArgumentFold weight) result q)) :
    D B Γ (programGraph denseMeasureMerge result ![hm,tm]) := by
  apply programCases denseMeasureMerge ![hm,tm] _
  intro β j Δ out keep report
  let p := q.relabel j
  let key := h.relabel j
  let rest := t.relabel j
  let l := hm.relabel j
  let r := tm.relabel j
  let value := result.relabel j
  have hc := exchangeImageFork j Δ keep cell
  have hh := exchangeImageFork j Δ keep head
  have ht := exchangeImageFork j Δ keep tail
  have hf := exchangeImageFork j Δ keep fold
  simp only [exchangeImageGraphRename] at hc ⊢
  simp only [exchangeImageUnaryRename] at hh ht hf
  simp only [binaryInputsRename] at report
  have compared := exact_DenseArgumentFoldCons weight p key rest r l out hc ht hh report
  have same := valueUnique (denseArgumentFold weight) out value ![p] compared hf
  exact outputTransport denseMeasureMerge out value ![l,r] same report

#print axioms exact_DenseArgumentFoldConsRecover

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1
