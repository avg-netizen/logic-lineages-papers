module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target d7833cab. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport LexicalPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1 (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1 (exact_FixedHeadResultGrammar)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberProofV1 (exact_ConstructorLexicalMember)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1 (memberTypeBody memberType)
open Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2 (exact_ParserMemberBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1 (exact_OpenLexicalMeasuredRawReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1 (exact_ParsedPayloadMember)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem lexicalCases (P : LexicalPrograms) (ctx raw : OTerm α) (goal : Formula α)
    (held : D B Γ (memberType P ctx raw))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ty : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (lexicalReport P (ctx.relabel j) (raw.relabel j) ty) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  obtain ⟨some⟩ := held
  let j : α → α ⊕ Fin 1 := Sum.inl
  let P' := memberTypeBody P ctx raw
  let Δ := P' :: Γ.map (fun f => f.relabel j)
  have branch := use (α ⊕ Fin 1) j Δ (.var (.inr 0))
    (fun f hf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨done⟩ := branch
  exact ⟨Derivation.existentialElimination some done⟩

theorem exact_OpenStatTypedRawMember : OpenStatTypedRawMember := by
  intro S K F Decl DA R TV HV fallback s baseM Q Pa decl B α Γ ctx raw scratch types child cap goal
    parser member args bound use
  have small := strictTrans child raw cap (exact_ParserMemberBound B α Γ raw scratch child parser member) bound
  apply exact_ParsedPayloadMember B α Γ raw scratch child goal parser member
  intro β j Δ keep physical
  have chosen := renameInto member j Δ keep
  rw [graphRename] at chosen
  have typed := renameInto args j Δ keep
  rw [lexicalReportRename] at typed
  have some := exact_ConstructorLexicalMember s F Decl DA R TV HV B β Δ
    (ctx.relabel j) (child.relabel j) (raw.relabel j) (scratch.relabel j) (types.relabel j)
    (andI physical (andI chosen typed))
  apply lexicalCases _ (ctx.relabel j) (child.relabel j) (goal.relabel j) some
  intro γ k Ω ty stay lexical
  let ren := k ∘ j
  have all := keepTwo keep stay
  have atQ := (exact_OpenLexicalMeasuredRawReports s (exact_FixedGrammarTypeInclusion S K) F Decl DA R TV HV fallback
    (exact_FixedHeadResultGrammar S K Decl decl) B γ Ω ((ctx.relabel j).relabel k) ty ((child.relabel j).relabel k)
    lexical).1
  have childBound := renameInto small ren Ω all
  rw [orderRename] at childBound
  have result := use γ ren Ω ty all (by simpa only [ren,Term.relabel_relabel] using atQ) childBound
  simpa only [ren,formulaRelabelComposition] using result

private theorem ordinaryReadRename {α β : Type} (h a : OTerm α) (j : α → β) :
    (markInput h a).relabel j =
      NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets.ordinaryKey (h.relabel j) (a.relabel j) := by
  simp only [markInput,NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.packedBodyRename,ID1Completion.GuardedSourceSyntaxProof.numeralRename,
    List.map_cons,List.map_nil,NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets.ordinaryKey,
    NumberedWindowInternalCoverOrdinaryLayerTargets.taggedTerm,NumberedWindowInternalCoverNamedLeavesTargets.namedTerm,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.packedBody,ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel]

theorem exact_OpenStatParentArguments : OpenStatParentArguments := by
  intro S K F Decl DA R TV HV fallback s baseM Q Pl Pa V headers B α Γ ctx ty f stored label base extras g args goal
    src dst use
  let A := lexicalFormer s F Decl DA R TV HV
  have source := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM A (exact_UnitAuxSyntaxHeaders V TV headers)
    B α Γ ctx ty (labelOutput f stored (ID1Completion.InternalTagArithmeticSyntaxProof.suc label) base extras) src
  have target := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM A (exact_UnitAuxSyntaxHeaders V TV headers)
    B α Γ ctx ty (markInput g args) dst
  apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx f stored
    (ID1Completion.InternalTagArithmeticSyntaxProof.suc label) base extras ty goal source
  intro β j Δ baseTypes _ keep _ _ _ _ baseList _
  have right := renameInto target j Δ keep
  rw [lexicalReportRename,ordinaryReadRename] at right
  apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B β Δ
    (ctx.relabel j) (g.relabel j) (args.relabel j) (ty.relabel j) (goal.relabel j) right
  intro γ k Ω argTypes stay _ _ _ targetList
  let ren := k ∘ j
  have left := renameInto baseList k Ω stay
  rw [lexicalReportRename] at left
  have result := use γ ren Ω (baseTypes.relabel k) argTypes (keepTwo keep stay)
    (by simpa only [ren,Term.relabel_relabel] using left)
    (by simpa only [ren,Term.relabel_relabel] using targetList)
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenStatTypedRawMember
#print axioms exact_OpenStatParentArguments

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsProofV1
