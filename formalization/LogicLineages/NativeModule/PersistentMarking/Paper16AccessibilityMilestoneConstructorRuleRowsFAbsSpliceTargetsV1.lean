module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)

/-- A singleton FAbs binder is replaced at depth zero by the same
replacement reported on the matrix argument column. -/
def FAbsBinderSplice : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg dom binder inserted : OTerm α),
    D B Γ (consGraph binder (boundTerm dom z) z) →
    D B Γ (consGraph inserted arg z) →
    D B Γ (graph3 (scratchMap (matrixScratchEntry (boundInstance H))) inserted binder arg z)

/-- Actual argument substitution on the FAbs extras is the ordered
append of the original extras with the inserted argument. Both
append endpoints are evidence in the original physical list codec. -/
def FAbsExtraSplice : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg dom oldRaw liftedRaw lambdaRaw outRaw old lifted lambda out binder inserted : OTerm α),
    D B Γ (parserGraph (suc old) oldRaw) →
    D B Γ (parserGraph (suc lifted) liftedRaw) →
    D B Γ (parserGraph (suc lambda) lambdaRaw) →
    D B Γ (parserGraph (suc out) outRaw) →
    D B Γ (consGraph binder (boundTerm dom z) z) →
    D B Γ (consGraph inserted arg z) →
    D B Γ (appendGraph lambda lifted binder) →
    D B Γ (appendGraph out old inserted) →
    D B Γ (graph3 (matrixArgumentValue (boundInstance H)) oldRaw arg z liftedRaw) →
    D B Γ (graph3 (matrixArgumentValue (boundInstance H)) outRaw arg z lambdaRaw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceTargetsV1
