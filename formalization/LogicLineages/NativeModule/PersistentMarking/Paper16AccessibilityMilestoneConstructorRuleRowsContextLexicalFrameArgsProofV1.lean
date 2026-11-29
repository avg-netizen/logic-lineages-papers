module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
  (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
  (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1 (exact_OpenGuardedArgsParser)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1 (parserPresent)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenPackedLexicalFrameArgs : OpenPackedLexicalFrameArgs := by
  intro s F Decl DA R TV HV B α Γ tag root arity slot kept fields ctx ty goal bound P A
    kind length source use
  rcases kind with h | h | h
  all_goals
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  · rcases fields with _ | ⟨head,_ | ⟨args,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at length
    apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B α Γ ctx head args ty goal source
    intro β j Δ argsTy keep _ _ _ report
    exact use β j Δ argsTy keep report
  · rcases fields with _ | ⟨head,_ | ⟨declared,_ | ⟨mark,_ | ⟨args,_ | ⟨extras,_ | ⟨x,xs⟩⟩⟩⟩⟩⟩
    all_goals try simp at length
    apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head declared mark
      args extras ty goal source
    intro β j Δ argsTy _ keep _ _ _ _ report _
    exact use β j Δ argsTy keep report
  · rcases fields with _ | ⟨head,_ | ⟨declared,_ | ⟨mark,_ | ⟨args,_ | ⟨extras,_ | ⟨x,xs⟩⟩⟩⟩⟩⟩
    all_goals try simp at length
    apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head declared mark
      args extras ty goal source
    intro β j Δ _ argsTy keep _ _ _ _ _ report
    exact use β j Δ argsTy keep report

theorem exact_OpenLexicalFrameArgsParser : OpenLexicalFrameArgsParser := by
  intro s F Decl DA R TV HV B α Γ ctx args argsTy typed
  let A := typedArgsPrograms s F Decl DA R TV HV
  apply exact_OpenLexicalIntrinsicCases B α Γ A.syntaxGuard A.annotation A.admission A.requirements
    ctx args argsTy (parserPresent args) typed
  intro β j Δ parsed need keep data
  have supplied := exact_OpenGuardedArgsParser (annType F Decl) TV HV (constantOne 1) B β Δ
    (args.relabel j) data.1
  simp only [parserPresent,NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.unaryRename,
    ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel]
  exact supplied

#print axioms exact_OpenPackedLexicalFrameArgs
#print axioms exact_OpenLexicalFrameArgsParser
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1
