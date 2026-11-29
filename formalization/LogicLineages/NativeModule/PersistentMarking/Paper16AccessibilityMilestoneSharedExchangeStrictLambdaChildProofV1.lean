module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildTargetsV4
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicShapeDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `48ad77ee4a481cb309c0c36eedad45a83bdf991d2c2dcece0df0111c0de6ce0c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (alignSource)
open NumberedWindowInternalLiteralAtomicShapeDecodeProof (exact_OpenLiteralAtomicShapeDecode)
open NumberedWindowInternalLiteralDescendingTickSupportProof (moveOrderRight)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (lambdaWitnessSmaller)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalLambdaSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCommonTupleLambdaWindowProofV1 (exact_OpenLexicalLambdaBodyWindow)
open Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildTargetsV4
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_OpenStrictFreeArgument : OpenStrictFreeArgument := by
  intro B α Γ u ctx ty arg goal free address use
  apply exact_OpenLiteralAtomicShapeDecode 0 1 u goal free
  intro β j Δ c t tail keep len literal
  rcases tail with _ | ⟨n,_ | ⟨extra,rest⟩⟩ <;> simp at len
  have reported := renameInto address j Δ keep
  simp only [addressReportRename] at reported
  have parts := alignSource (u.relabel j) c t (namedTerm 0 t n)
    (ctx.relabel j) (ty.relabel j) (arg.relabel j) literal reported
  exact use β j Δ keep ⟨t,n,parts.2.2⟩

private theorem firstOfCons (d c t v : OTerm α)
    (equal : D B Γ (eqn (rawCons d c) (rawCons t v))) : D B Γ (eqn d t) := by
  obtain ⟨left⟩ := canonicalCell (body := B) (Γ := Γ) d c
  obtain ⟨right⟩ := canonicalCell (body := B) (Γ := Γ) t v
  have moved := headTransport cellHead d (rawCons d c) (rawCons t v) Fin.elim0 equal
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight left)⟩
  exact valueUnique cellHead d t ![rawCons t v] moved
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight right)⟩

private theorem binderAgreement (s : Settings) (F Decl DA R TV HV : Program 1)
    (ctx dom cod binder a : OTerm α)
    (held : D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV)
      ctx (lambdaTerm binder a) (rawCons dom cod))) :
    D B Γ (eqn binder dom) := by
  apply exact_OpenLexicalLambdaSource s F Decl DA R TV HV B α Γ ctx binder a
    (rawCons dom cod) (eqn binder dom) held
  intro β j Δ cod' _ same _ _
  simp only [eqnRelabel]
  exact (firstOfCons (dom.relabel j) (cod.relabel j) (binder.relabel j) cod'
    (by simpa only [rawConsRename] using same)).map symm

private theorem binderMove (d e a : OTerm α) (same : D B Γ (eqn d e)) :
    D B Γ (eqn (lambdaTerm d a) (lambdaTerm e a)) :=
  exact_PackedEndpointCongruence B α Γ 2 [d,a] [e,a] (.cons same (.cons ⟨refl a⟩ .nil))

set_option maxHeartbeats 800000 in
theorem exact_OpenStrictLambdaChild : OpenStrictLambdaChild := by
  intro S K F Decl DA R TV HV fallback leaf other s Pl Tg base V baseM Q old P decl headers
    B α Γ ctx dom cod q w r d a inner e b parts left right own
  have sourceShape : D B Γ (eqn q (lambdaTerm d a)) := parts.source
  have targetShape : D B Γ (eqn r (lambdaTerm e b)) := parts.target
  have input : D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm d a)) :=
    exact_OpenStrictRetapeTypeAndRaw Q ctx (rawCons dom cod) (rawCons dom cod)
      q (lambdaTerm d a) (suc z) ⟨refl _⟩ sourceShape left
  have lexical : D B Γ (lexicalReport Pl ctx (lambdaTerm d a) (rawCons dom cod)) :=
    exact_CoherentWindowErasure s F Decl DA R HV V TV baseM (lexicalFormer s F Decl DA R TV HV)
      (exact_UnitAuxSyntaxHeaders V TV headers) B α Γ ctx (rawCons dom cod) (lambdaTerm d a) input
  have binder := binderAgreement s F Decl DA R TV HV ctx dom cod d a lexical
  have binder' : D B Γ (eqn e dom) := by
    obtain ⟨moved⟩ := parts.binder
    obtain ⟨fixed⟩ := binder
    exact ⟨trans (symm moved) fixed⟩
  have qShape : D B Γ (eqn q (lambdaTerm dom a)) := by
    obtain ⟨fixed⟩ := binderMove d dom a binder
    exact sourceShape.map (fun actual => trans actual fixed)
  have rShape : D B Γ (eqn r (lambdaTerm dom b)) := by
    obtain ⟨fixed⟩ := binderMove e dom b binder'
    exact targetShape.map (fun actual => trans actual fixed)
  have childQ (p child : OTerm α) (shape : D B Γ (eqn p (lambdaTerm dom child)))
      (held : D B Γ (windowAt Q ctx (rawCons dom cod) p)) :
      D B Γ (windowAt Q (rawCons dom ctx) cod child) := by
    have parent : D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm dom child)) :=
      exact_OpenStrictRetapeTypeAndRaw Q ctx (rawCons dom cod) (rawCons dom cod)
        p (lambdaTerm dom child) (suc z) ⟨refl _⟩ shape held
    exact exact_OpenLexicalLambdaBodyWindow S K F Decl DA R TV HV fallback decl headers
      B α Γ ctx dom cod child parent
  have l := childQ q a qShape left
  have r' := childQ r b rShape right
  have small := moveOrderRight inner _ w (lambdaWitnessSmaller inner) (parts.witness.map symm)
  exact ⟨qShape,rShape,small,l,r',
    exact_OpenRebuildLambdaChildRaw s base Tg V TV baseM leaf other (rawCons dom ctx) cod a inner b l r' own⟩

#print axioms exact_OpenStrictFreeArgument
#print axioms exact_OpenStrictLambdaChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildProofV1
