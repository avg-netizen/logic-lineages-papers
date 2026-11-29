module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1 (exact_OpenLexicalAuxiliarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
  (exact_OpenLexicalLambdaSource exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsTargetsV1
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem tailEq (d x y : OTerm α) (same : D B Γ (eqn (rawCons d x) (rawCons d y))) :
    D B Γ (eqn x y) := by
  have xRead : D B Γ (unary cellTail x (rawCons d x)) :=
    andR (andR (canonicalCell d x))
  have yRead : D B Γ (unary cellTail y (rawCons d y)) :=
    andR (andR (canonicalCell d y))
  exact valueUnique cellTail x y ![rawCons d y]
    (exchangeImageUnaryTape cellTail (rawCons d x) (rawCons d y) x same xRead) yRead

set_option maxHeartbeats 320000 in
theorem exact_OpenActualBetaImageOperands : OpenActualBetaImageOperands := by
  intro S K F Decl DA R TV HV fallback s P V Va M Q headers B α Γ ctx ty dom cod inner body report
  let fn := lambdaTerm dom body
  let q := auxiliaryTerm dom cod fn inner
  let goal := eqn ty cod ⊓ (lexicalReport P ctx inner dom ⊓ lexicalReport P (rawCons dom ctx) body cod)
  have raw := exact_CoherentWindowErasure s F Decl DA R HV V TV M
    (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers) B α Γ ctx ty q report
  have shown : D B Γ goal := by
    refine exact_OpenLexicalAuxiliarySource s F Decl DA R TV HV B α Γ ctx dom cod fn inner ty goal raw ?_
    intro β j Δ keep tyEq _ _ atFn atArg
    have shaped : D B Δ (lexicalReport P (ctx.relabel j) (lambdaTerm (dom.relabel j) (body.relabel j))
        (rawCons (dom.relabel j) (cod.relabel j))) := by
      simpa only [fn,lambdaRename] using atFn
    refine exact_OpenLexicalLambdaSource s F Decl DA R TV HV B β Δ
      (ctx.relabel j) (dom.relabel j) (body.relabel j) (rawCons (dom.relabel j) (cod.relabel j))
      (goal.relabel j) shaped ?_
    intro γ k Θ found stay arrowEq _ child
    let ren := k ∘ j
    let d := dom.relabel ren
    let c := cod.relabel ren
    let x := ctx.relabel ren
    let b := body.relabel ren
    have shape : D B Θ (eqn (rawCons d c) (rawCons d found)) := by
      simpa only [rawConsRename,Term.relabel_relabel,ren,d,c] using arrowEq
    have bodyTyped : D B Θ (lexicalReport P (rawCons d x) b c) :=
      exact_OpenLexicalTypeTransport P B γ Θ (rawCons d x) b found c (tailEq d c found shape |>.map symm)
        (by simpa only [Term.relabel_relabel,ren,d,x,b] using child)
    have argTyped : D B Θ (lexicalReport P x (inner.relabel ren) d) := by
      simpa only [lexicalReportRename,Term.relabel_relabel,ren,d,x] using renameInto atArg k Θ stay
    have same : D B Θ (eqn (ty.relabel ren) c) := by
      simpa only [eqnRelabel,Term.relabel_relabel,ren,c] using renameInto tyEq k Θ stay
    rw [formulaRelabelComposition]
    simpa only [goal,conjunctionRename,eqnRelabel,lexicalReportRename,rawConsRename,d,c,x,b] using
      andI same (andI argTyped bodyTyped)
  exact ⟨andL shown,andL (andR shown),andR (andR shown)⟩

#print axioms exact_OpenActualBetaImageOperands

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsProofV1
