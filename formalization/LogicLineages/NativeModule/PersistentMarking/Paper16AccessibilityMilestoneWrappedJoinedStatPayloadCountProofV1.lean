module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Frozen afc76511. Read the default branch separately from an actual
positive parser run, with no type or positivity hypothesis on the raw list. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorZero predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc symm)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1 (exact_OpenPoolLengthNil)
open Paper16AccessibilityMilestoneCommonTupleStatRepackBoundsProofV1 (exact_OpenPositiveParsedCountBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem payloadAt (raw out code : OTerm α) (read : D B Γ (unary parsedPayload code raw))
    (parsed : D B Γ (unary parser out raw)) :
    D B Γ (programGraph predecessor code (Fin.cons out Fin.elim0)) := by
  apply compositionRecover predecessor (Fin.cons parser Fin.elim0) code ![raw] (Fin.cons out Fin.elim0) read
  intro k
  obtain rfl := Fin.eq_zero k
  exact parsed

theorem exact_OpenStatParsedPayloadCountBound : OpenStatParsedPayloadCountBound := by
  intro B α Γ raw scratch count payload counted
  let goal := ltF count (suc raw)
  apply optionGraphCases parser ![raw] goal
  · intro β j Δ keep none
    let r := raw.relabel j
    let c := scratch.relabel j
    let n := count.relabel j
    have p := renameInto payload j Δ keep
    have lengths := renameInto counted j Δ keep
    rw [unaryRename] at p lengths
    have nil : D B Δ (unary parser z r) := by
      simpa only [unary,inputsRename,r] using none
    have got := payloadAt r z c p nil
    have zero := valueUnique predecessor c z (Fin.cons z Fin.elim0) got predecessorZero
    have countNil : D B Δ (unary poolLength n z) :=
      inputsTransport poolLength n ![c] ![z] (fun k => Fin.cases zero (fun i => Fin.elim0 i) k) lengths
    obtain ⟨empty⟩ := valueUnique poolLength z n ![z] (exact_OpenPoolLengthNil B β Δ) countNil
    simp only [goal,orderRename,sucRelabel]
    exact ⟨orderLeft (suc r) empty (zeroLessSuccessor r)⟩
  · intro β j Δ decoded keep positive
    let r := raw.relabel j
    let c := scratch.relabel j
    let n := count.relabel j
    have p := renameInto payload j Δ keep
    have lengths := renameInto counted j Δ keep
    rw [unaryRename] at p lengths
    have next : D B Δ (unary parser (suc decoded) r) := by
      simpa only [unary,inputsRename,r] using positive
    have got := payloadAt r (suc decoded) c p next
    have same := valueUnique predecessor decoded c (Fin.cons (suc decoded) Fin.elim0)
      (predecessorSuccessor decoded) got
    have parsed : D B Δ (positiveGraph r c) :=
      outputTransport parser (suc decoded) (suc c) ![r] (same.map congSuc) next
    simp only [goal,orderRename,sucRelabel]
    exact exact_OpenPositiveParsedCountBound B β Δ r c n parsed lengths

#print axioms exact_OpenStatParsedPayloadCountBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1
