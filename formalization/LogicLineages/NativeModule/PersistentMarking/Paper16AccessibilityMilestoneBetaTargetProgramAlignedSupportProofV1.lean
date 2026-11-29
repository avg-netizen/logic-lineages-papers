module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof (reportCases)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof (rawLambdaTermRename)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalLiteralHopCarrierOpenProof (exact_OpenRawWithTargetReport)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportTargetsV1

attribute [local irreducible] programGraph

theorem exact_AddressReportRetape : AddressReportRetape := by
  intro B α Γ y sc st after ctx ty selected original scope typeEq indexEq
  obtain ⟨held⟩ := original
  let fields := Derivation.conjunctionRight held
  let rest := Derivation.conjunctionRight fields
  obtain ⟨c⟩ := outputTransport rawContext sc ctx ![y] scope ⟨Derivation.conjunctionLeft fields⟩
  obtain ⟨t⟩ := outputTransport rawResult st ty ![y] typeEq ⟨Derivation.conjunctionLeft rest⟩
  obtain ⟨atSelected⟩ := outputTransport rawLeast after selected ![y] indexEq ⟨Derivation.conjunctionRight rest⟩
  exact ⟨Derivation.conjunctionIntroduction (Derivation.conjunctionLeft held)
    (Derivation.conjunctionIntroduction c (Derivation.conjunctionIntroduction t atSelected))⟩

theorem exact_ScalarFromReportedHop : ScalarFromReportedHop := by
  intro i cv tv raw L B α Γ y sc st before after cert address validContext validType held
  let R := rawWithTarget i cv tv raw L
  apply reportCases R L sc st before cert after (unary i (suc z) y) held
  intro β j Δ q w r keep opened
  rw [unaryRename,sucRelabel,zRelabel]
  let c := sc.relabel j
  let t := st.relabel j
  let k := after.relabel j
  let y' := y.relabel j
  have context := renameInto validContext j Δ keep
  have result := renameInto validType j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at context result
  have addr := renameInto address j Δ keep
  rw [addressReportRename] at addr
  obtain ⟨rawCall⟩ := opened
  let actual := Derivation.conjunctionRight rawCall
  let min := Derivation.conjunctionRight (Derivation.conjunctionRight actual)
  obtain ⟨gates⟩ := exact_OpenRawWithTargetReport i cv tv raw L c t q w r k
    context result ⟨min⟩ ⟨Derivation.conjunctionLeft actual⟩
  have literal := rebuildAddress y' c t k c t k addr ⟨refl c⟩ ⟨refl t⟩ ⟨refl k⟩
  exact headTransport i (suc z) (addressTerm c t k) y' Fin.elim0
    (literal.map symm) ⟨Derivation.conjunctionRight gates⟩

theorem exact_AlignedBetaRowRename : AlignedBetaRowRename := by
  intro L₀ L U B α β Γ Δ j keep ctx dom cod fn arg sc st after q r d e f a bind body y row
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [eqnRelabel,auxiliaryRename] using renameInto row.source j Δ keep
  · simpa only [eqnRelabel,rawLambdaTermRename] using renameInto row.functionShape j Δ keep
  · simpa only [eqnRelabel] using renameInto row.binderType j Δ keep
  · simpa only [eqnRelabel] using renameInto row.domain j Δ keep
  · simpa only [eqnRelabel] using renameInto row.codomain j Δ keep
  · simpa only [programRename,tripleInputsRename,rawConsRename,sucRelabel] using renameInto row.functionClass j Δ keep
  · simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto row.argumentClass j Δ keep
  · simpa only [programRename,binaryInputsRename,sucRelabel] using renameInto row.instanceRun j Δ keep
  · simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto row.targetClass j Δ keep
  · simpa only [addressReportRename] using renameInto row.targetAddress j Δ keep

#print axioms exact_AddressReportRetape
#print axioms exact_ScalarFromReportedHop
#print axioms exact_AlignedBetaRowRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportProofV1

