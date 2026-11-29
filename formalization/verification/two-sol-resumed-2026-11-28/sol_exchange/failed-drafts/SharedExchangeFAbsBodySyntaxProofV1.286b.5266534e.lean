module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsBodySyntaxTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsBodySyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalLambdaSource)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1 (exact_FixedHeadResultGrammar)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1 (exact_OpenLexicalMeasuredRawReports)
open Paper16AccessibilityMilestoneSharedExchangeFAbsBodySyntaxTargetsV1
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)

attribute [local irreducible] programGraph

theorem exact_OpenActualFAbsBodySyntax : OpenActualFAbsBodySyntax := by
  intro S K F Decl DA R TV HV fallback s P V Va M Q decl headers B α Γ ctx ty dom body typed
  have headerVa := exact_UnitAuxSyntaxHeaders V TV headers
  have original := exact_CoherentWindowErasure s F Decl DA R TV HV V TV M
    (lexicalFormer s F Decl DA R TV HV) headerVa B α Γ ctx ty (lambdaTerm dom body) typed
  refine exact_OpenLexicalLambdaSource s F Decl DA R TV HV B α Γ ctx dom body ty (unary Va (suc z) body) original ?_
  intro β j Δ cod keep _ _ child
  have reports := exact_OpenLexicalMeasuredRawReports s (exact_FixedGrammarTypeInclusion S K)
    F Decl DA R TV HV fallback (exact_FixedHeadResultGrammar S K Decl decl)
    B β Δ (rawCons (dom.relabel j) (ctx.relabel j)) cod (body.relabel j) child
  simpa only [unaryRename,sucRelabel,zRelabel] using reports.2.2.2

#print axioms exact_OpenActualFAbsBodySyntax

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsBodySyntaxProofV1
