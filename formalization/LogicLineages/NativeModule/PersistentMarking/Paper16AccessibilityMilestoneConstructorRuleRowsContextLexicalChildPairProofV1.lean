module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalChildPairTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalChildPairProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename inputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldProofV1 (exact_OpenLexicalArgsMember)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairProofV2 (exact_OpenTypedPairedMembership)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsProofV1 (exact_OpenTypedPairedAnnotation)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalChildPairTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalTypedChildPair : OpenLexicalTypedChildPair := by
  intro s F Decl DA R TV HV slot B α Γ ctx q w r index qs rs left right a b srcTy dstTy goal
    Ann P A indexRead srcRead dstRead parsedSrc parsedDst typedSrc typedDst checked use
  apply exact_OpenTypedPairedAnnotation Ann slot B α Γ q w r a b goal checked
  intro β j Δ τ keep annA annB
  have selIndex := renameInto indexRead j Δ keep
  have selSrc := renameInto srcRead j Δ keep
  have selDst := renameInto dstRead j Δ keep
  have pair := renameInto checked j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at selIndex selSrc selDst pair
  have leftParse := renameInto parsedSrc j Δ keep
  have rightParse := renameInto parsedDst j Δ keep
  simp only [positiveGraph,programRename,inputsRename,sucRelabel] at leftParse rightParse
  obtain ⟨_,_,⟨members⟩⟩ := exact_OpenTypedPairedMembership Ann slot B β Δ
    (q.relabel j) (w.relabel j) (r.relabel j) (index.relabel j) (qs.relabel j) (rs.relabel j)
    (left.relabel j) (right.relabel j) (a.relabel j) (b.relabel j) τ τ
    selIndex selSrc selDst leftParse rightParse annA annB pair
  have leftArgs := renameInto typedSrc j Δ keep
  have rightArgs := renameInto typedDst j Δ keep
  rw [lexicalReportRename] at leftArgs rightArgs
  have foundLeft := exact_OpenLexicalArgsMember s F Decl DA R TV HV B β Δ (ctx.relabel j)
    (a.relabel j) τ (qs.relabel j) (left.relabel j) (srcTy.relabel j) leftParse
    ⟨Derivation.conjunctionLeft members⟩ leftArgs annA
  have foundRight := exact_OpenLexicalArgsMember s F Decl DA R TV HV B β Δ (ctx.relabel j)
    (b.relabel j) τ (rs.relabel j) (right.relabel j) (dstTy.relabel j) rightParse
    ⟨Derivation.conjunctionRight members⟩ rightArgs annB
  exact use β j Δ τ keep annA annB ⟨Derivation.conjunctionLeft members⟩
    ⟨Derivation.conjunctionRight members⟩ foundLeft foundRight

#print axioms exact_OpenLexicalTypedChildPair
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalChildPairProofV1
