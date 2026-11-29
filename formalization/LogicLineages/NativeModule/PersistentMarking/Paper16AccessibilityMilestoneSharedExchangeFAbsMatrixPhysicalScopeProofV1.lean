module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqnRelabel sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem fAbsLabelRename (f ty label bs es : OTerm α) (j : α → β) :
    (labelOutput f ty label bs es).relabel j =
      labelOutput (f.relabel j) (ty.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

theorem fAbsLambdaRename (f dom cod label bs es : OTerm α) (j : α → β) :
    (fAbsLambdaTerm f dom cod label bs es).relabel j =
      fAbsLambdaTerm (f.relabel j) (dom.relabel j) (cod.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [fAbsLambdaTerm,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

theorem fAbsBoundRename (dom i : OTerm α) (j : α → β) :
    (boundTerm dom i).relabel j = boundTerm (dom.relabel j) (i.relabel j) := by
  simp only [boundTerm,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

theorem fAbsPhysicalImageRename (f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton left right : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (frame : FAbsPhysicalImage B Γ f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton left right) :
    FAbsPhysicalImage B Δ (f.relabel j) (dom.relabel j) (cod.relabel j) (label.relabel j)
      (bs.relabel j) (es.relabel j) (liftedBs.relabel j) (liftedEs.relabel j) (fullEs.relabel j)
      (old.relabel j) (parsed.relabel j) (joined.relabel j) (singleton.relabel j) (left.relabel j) (right.relabel j) := by
  constructor
  · simpa only [eqnRelabel,fAbsLabelRename,rawConsRename,sucRelabel] using renameInto frame.source j Δ keep
  · simpa only [eqnRelabel,fAbsLambdaRename] using renameInto frame.target j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto frame.sourceParse j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel,zRelabel] using renameInto frame.shiftBase j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel,zRelabel] using renameInto frame.shiftExtras j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto frame.liftedParse j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto frame.wholeParse j Δ keep
  · simpa only [consGraphRename,fAbsBoundRename,zRelabel] using renameInto frame.binder j Δ keep
  · simpa only [appendRename] using renameInto frame.splice j Δ keep

theorem fAbsImageColumnsRename (M : Program 3)
    (arg depth bs es liftedBs liftedEs fullEs nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (columns : FAbsImageColumns M B Γ arg depth bs es liftedBs liftedEs fullEs nextBs nextEs
      nextLiftedBs nextLiftedEs nextFullEs) :
    FAbsImageColumns M B Δ (arg.relabel j) (depth.relabel j) (bs.relabel j) (es.relabel j) (liftedBs.relabel j)
      (liftedEs.relabel j) (fullEs.relabel j) (nextBs.relabel j) (nextEs.relabel j)
      (nextLiftedBs.relabel j) (nextLiftedEs.relabel j) (nextFullEs.relabel j) := by
  constructor
  · simpa only [matrixColumnReportRename] using renameInto columns.sourceBase j Δ keep
  · simpa only [matrixColumnReportRename] using renameInto columns.sourceExtras j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel] using renameInto columns.liftedBase j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel] using renameInto columns.liftedExtras j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel] using renameInto columns.wholeExtras j Δ keep

#print axioms fAbsLabelRename
#print axioms fAbsLambdaRename
#print axioms fAbsBoundRename
#print axioms fAbsPhysicalImageRename
#print axioms fAbsImageColumnsRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1
