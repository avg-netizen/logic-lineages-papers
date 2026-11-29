module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombinePairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaMeasureRowBumpProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaSelectedMeasurePairCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.Continuation20261116.OriginalExchangeBoundsPreservation.MergeRecoverProof

/-! The literal cons merge equals the earlier sum/max merge with one node
added to its head weight. Frozen target SHA-256
`842f72a4588812aeaffb2dcaf38ae613f1088e116e04c5b22781a1aefe353cb2`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMergeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add leftSuccessor)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc)
open ID1Completion.SourceComputabilityCompletion.Continuation20261115.OriginalBoundsRecombination (merge)
open ID1Completion.SourceComputabilityCompletion.Continuation20261116.OriginalExchangeBoundsPreservation.MergeRecoverProof
  (pairAtMaximum)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine maximum)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalChosenAuxMeasureCombinePairProof (pairFromCombine)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverLambdaMeasureRowBumpProof (exact_OpenCoverLambdaBumpPair)
open NumberedWindowInternalCoverLambdaSelectedMeasurePairCasesProof (codePairCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem compareAtMaximum (head tail bumped combined merged hd hw td tw value : OTerm α)
    (headPair : D B Γ (codePair head hd hw)) (tailPair : D B Γ (codePair tail td tw))
    (bump : D B Γ (unary lambdaBump bumped head))
    (sparse : D B Γ (programGraph chosenCombine combined ![head,tail]))
    (dense : D B Γ (programGraph merge merged ![bumped,tail]))
    (largest : D B Γ (programGraph maximum value ![hw,tw])) :
    D B Γ (eqn combined merged) := by
  have left := pairFromCombine combined head tail hd td hw tw value headPair tailPair sparse largest
  have bumpedPair := exact_OpenCoverLambdaBumpPair B α Γ bumped head hd hw headPair bump
  have oldRight := pairAtMaximum bumped tail (suc hd) hw td tw value merged bumpedPair tailPair largest dense
  have right : D B Γ (codePair merged (suc (add hd td)) value) :=
    headTransport pairing merged (add (suc hd) td) (suc (add hd td))
      (Fin.cons value Fin.elim0) ⟨leftSuccessor hd td⟩ oldRight
  exact valueUnique pairing combined merged ![suc (add hd td),value] left right

private theorem comparePaired (head tail bumped combined merged hd hw td tw : OTerm α)
    (headPair : D B Γ (codePair head hd hw)) (tailPair : D B Γ (codePair tail td tw))
    (bump : D B Γ (unary lambdaBump bumped head))
    (sparse : D B Γ (programGraph chosenCombine combined ![head,tail]))
    (dense : D B Γ (programGraph merge merged ![bumped,tail])) :
    D B Γ (eqn combined merged) := by
  apply programCases maximum ![hw,tw] _
  intro β j Δ value keep largest
  have hp := exchangeImageFork j Δ keep headPair
  have tp := exchangeImageFork j Δ keep tailPair
  have bm := exchangeImageFork j Δ keep bump
  have sp := exchangeImageFork j Δ keep sparse
  have ds := exchangeImageFork j Δ keep dense
  simp only [codePair,exchangeImageGraphRename] at hp tp
  simp only [exchangeImageGraphRename] at sp ds
  simp only [exchangeImageUnaryRename] at bm
  simp only [NumberedWindowInternalSparseFieldParserOpenSyntaxProof.binaryInputsRename] at largest
  rw [eqnRelabel]
  exact compareAtMaximum (head.relabel j) (tail.relabel j) (bumped.relabel j) (combined.relabel j)
    (merged.relabel j) (hd.relabel j) (hw.relabel j) (td.relabel j) (tw.relabel j) value hp tp bm sp ds largest

theorem exact_OpenBumpedMeasureMerge : OpenBumpedMeasureMerge := by
  intro B α Γ head tail bumped combined merged bump sparse dense
  apply codePairCases head (eqn combined merged)
  intro β j Δ hd hw keep headPair
  have bm := exchangeImageFork j Δ keep bump
  have sp := exchangeImageFork j Δ keep sparse
  have ds := exchangeImageFork j Δ keep dense
  simp only [exchangeImageGraphRename] at sp ds
  simp only [exchangeImageUnaryRename] at bm
  rw [eqnRelabel]
  apply codePairCases (tail.relabel j) _
  intro γ k Θ td tw retain tailPair
  have hp := exchangeImageFork k Θ retain headPair
  have bm' := exchangeImageFork k Θ retain bm
  have sp' := exchangeImageFork k Θ retain sp
  have ds' := exchangeImageFork k Θ retain ds
  simp only [codePair,exchangeImageGraphRename] at hp
  simp only [exchangeImageGraphRename] at sp' ds'
  simp only [exchangeImageUnaryRename] at bm'
  rw [eqnRelabel]
  exact comparePaired ((head.relabel j).relabel k) ((tail.relabel j).relabel k) ((bumped.relabel j).relabel k)
    ((combined.relabel j).relabel k) ((merged.relabel j).relabel k) (hd.relabel k) (hw.relabel k)
    td tw hp tailPair bm' sp' ds'

#print axioms exact_OpenBumpedMeasureMerge

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMergeProofV1
