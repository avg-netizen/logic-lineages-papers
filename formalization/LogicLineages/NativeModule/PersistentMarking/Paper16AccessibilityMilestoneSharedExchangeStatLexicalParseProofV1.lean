module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatLexicalParseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatLexicalParseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1 (exact_OpenGuardedArgsParserCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1 (exact_OpenLexicalFrameArgsParser)
open Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1 (parsedPayloadReport)
open Paper16AccessibilityMilestoneSharedExchangeStatLexicalParseTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenStatLexicalParsedPayload : OpenStatLexicalParsedPayload := by
  intro s F Decl DA R TV HV B α Γ ctx raw types scratch typed watched
  have present := exact_OpenLexicalFrameArgsParser s F Decl DA R TV HV B α Γ ctx raw types typed
  refine exact_OpenGuardedArgsParserCases B α Γ raw (parserGraph (suc scratch) raw) present ?_
  intro β j Δ actual keep read
  let q := raw.relabel j
  let a := scratch.relabel j
  have parsed : D B Δ (parserGraph (suc actual) q) := read
  have value : D B Δ (unary parsedPayload a q) := by
    simpa only [unaryRename,q,a] using renameInto watched j Δ keep
  have reconstructed := parsedPayloadReport actual q parsed
  have eq := valueUnique parsedPayload actual a ![q] reconstructed value
  simp only [parserRename,sucRelabel]
  exact outputTransport parser (suc actual) (suc a) ![q] (eq.map congSuc) parsed

#print axioms exact_OpenStatLexicalParsedPayload

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatLexicalParseProofV1
