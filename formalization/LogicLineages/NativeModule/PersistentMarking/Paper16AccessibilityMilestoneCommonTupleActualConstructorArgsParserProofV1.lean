module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1 (parserPresent)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsProofV1
  (exact_OpenPackedLexicalFrameArgs exact_OpenLexicalFrameArgsParser)
open Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserTargetsV1
attribute [local irreducible] programGraph

private theorem parsedAtSlot (s : Settings) (F Decl DA R TV HV : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag root arity slot : Nat) (kept : List Nat) (fields : List (OTerm α))
    (ctx ty moving : OTerm α) (bound : slot < fields.length)
    (slotEq : fields[slot] = moving) (kind : ConstructorFrameKind tag root arity slot kept)
    (length : fields.length = arity)
    (lexical : D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) ctx
      (rawCons (numeral root) (packedBody fields)) ty)) : D B Γ (parserPresent moving) := by
  apply exact_OpenPackedLexicalFrameArgs s F Decl DA R TV HV B α Γ tag root arity slot kept
    fields ctx ty (parserPresent moving) bound kind length lexical
  intro β j Δ argsTy keep args
  simp only [slotEq] at args
  have parsed := exact_OpenLexicalFrameArgsParser s F Decl DA R TV HV B β Δ
    (ctx.relabel j) (moving.relabel j) argsTy args
  simpa only [parserPresent,unaryRename,sucRelabel,zRelabel] using parsed

theorem exact_OpenActualConstructorArgsParser : OpenActualConstructorArgsParser := by
  intro S K F Decl DA R TV HV fallback s Pl V baseM Q headers B α Γ numbered extras
    ctx ty head written stamp fixed moving selected
  have lexical := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM
    (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers)
    B α Γ ctx ty _ selected
  cases numbered
  · change D B Γ (lexicalReport Pl ctx (rawCons (numeral 4) (packedBody [head,moving])) ty) at lexical
    exact parsedAtSlot s F Decl DA R TV HV B α Γ 2 4 2 1 [0] [head,moving]
      ctx ty moving (by simp) rfl (.inl rfl) rfl lexical
  · cases extras
    · change D B Γ (lexicalReport Pl ctx (rawCons (numeral 5)
        (packedBody [head,written,stamp,moving,fixed])) ty) at lexical
      exact parsedAtSlot s F Decl DA R TV HV B α Γ 3 5 5 3 [0,1,2,4]
        [head,written,stamp,moving,fixed] ctx ty moving (by simp) rfl (.inr (.inl rfl)) rfl lexical
    · change D B Γ (lexicalReport Pl ctx (rawCons (numeral 5)
        (packedBody [head,written,stamp,fixed,moving])) ty) at lexical
      exact parsedAtSlot s F Decl DA R TV HV B α Γ 4 5 5 4 [0,1,2,3]
        [head,written,stamp,fixed,moving] ctx ty moving (by simp) rfl (.inr (.inr rfl)) rfl lexical
#print axioms exact_OpenActualConstructorArgsParser
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserProofV1
