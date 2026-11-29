module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameTapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameTapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (nodeAtCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1 (exact_OpenLexicalResultRetape)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1
  (exact_OpenLiteralFrameSlot exact_OpenLiteralFrameNonAux)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentProofV1
  (exact_OpenLexicalMeasuredNonAuxParent)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1
  (exact_OpenPackedLexicalFrameArgs exact_OpenLexicalFrameArgsParser)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
  (exact_OpenGuardedArgsParserCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameTapeTargetsV1

attribute [local irreducible] programGraph

private theorem frameFacts (tag root arity slot : Nat) (kept : List Nat)
    (kind : ConstructorFrameKind tag root arity slot kept) : root ≠ 6 ∧ slot < arity := by
  rcases kind with h | h | h
  all_goals
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    decide

theorem exact_OpenLexicalFrameTape : OpenLexicalFrameTape := by
  intro s F Decl DA R TV HV fallback B α Γ tag root arity slot kept i ctx ty q w r goal xs A
    kind gate window use
  have facts := frameFacts tag root arity slot kept kind
  apply nodeAtCases root arity i xs goal gate
  intro β j Δ values keep length shape reports
  let ys : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
  have tape : (fun n => (xs n).relabel j) = ys := tripleInputsRename q w r j
  have point : (xs i).relabel j = ys i := congrFun tape i
  rw [point] at shape reports
  have parent := renameInto window j Δ keep
  rw [windowRename,point] at parent
  have admittedParent := exact_OpenLexicalMeasuredNonAuxParent s F Decl DA R TV HV fallback B β Δ
    (ctx.relabel j) (ty.relabel j) (ys i) (exact_OpenLiteralFrameNonAux root facts.1 _ values shape) parent
  let lit := rawCons (numeral root) (packedBody values)
  let P := typedTermPrograms s F Decl DA R TV HV
  have typed := exact_OpenLexicalResultRetape P B β Δ (ctx.relabel j) (ys i) lit (ty.relabel j)
    shape admittedParent
  have bound : slot < values.length := by simpa only [length] using facts.2
  let args := values[slot]
  have read := exact_OpenLiteralFrameSlot B β Δ ys i values slot bound reports
  apply exact_OpenPackedLexicalFrameArgs s F Decl DA R TV HV B β Δ tag root arity slot kept values
    (ctx.relabel j) (ty.relabel j) (goal.relabel j) bound kind length typed
  intro γ k Ω argsTy stay argReport
  have parse := exact_OpenLexicalFrameArgsParser s F Decl DA R TV HV B γ Ω
    ((ctx.relabel j).relabel k) (args.relabel k) argsTy argReport
  apply exact_OpenGuardedArgsParserCases B γ Ω (args.relabel k) ((goal.relabel j).relabel k) parse
  intro δ m Ξ scratch extra parsed
  let j' := m ∘ k
  let m' := j' ∘ j
  have fromNode (u : Formula β) (mem : u ∈ Δ) : u.relabel j' ∈ Ξ := by
    simpa only [j',formulaRelabelComposition] using extra (u.relabel k) (stay u mem)
  have retain (u : Formula α) (mem : u ∈ Γ) : u.relabel m' ∈ Ξ := by
    simpa only [m',formulaRelabelComposition] using fromNode (u.relabel j) (keep u mem)
  have field := renameInto read j' Ξ fromNode
  have lexical := renameInto argReport m Ξ extra
  have field' : D B Ξ (programGraph (frameSlot slot i)
      (args.relabel j') ![q.relabel m',w.relabel m',r.relabel m']) := by
    simpa only [args,ys,programRename,tripleInputsRename,Term.relabel_relabel,m'] using field
  have lexical' : D B Ξ (lexicalReport A
      (ctx.relabel m') (args.relabel j') (argsTy.relabel m)) := by
    simpa only [lexicalReportRename,Term.relabel_relabel,m',j',args,Function.comp_assoc] using lexical
  have parsed' : D B Ξ (positiveGraph (args.relabel j') scratch) := by
    simpa only [j',Term.relabel_relabel] using parsed
  have returned := use δ m' Ξ (args.relabel j') (argsTy.relabel m) scratch retain field' lexical' parsed'
  simpa only [m',j',formulaRelabelComposition,Function.comp_assoc] using returned

#print axioms exact_OpenLexicalFrameTape
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameTapeProofV1
