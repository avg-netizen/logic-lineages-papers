module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

/-! The original FAbs suffix remains the exact same singleton fresh
variable under the actual matrix at the incremented binder depth. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenFAbsRetainedBinder : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (input depth dom : OTerm α),
    D B Γ (matrixColumnReport true (boundInstance H) input (suc depth) (boundTerm dom z) (boundTerm dom z))

def OpenFAbsMappedAppend : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom lifted whole leftImage wholeImage source suffix joined image exported : OTerm α),
    let M := boundInstance H
    D B Γ (parserGraph (suc source) lifted) →
    D B Γ (parserGraph (suc joined) whole) →
    D B Γ (consGraph suffix (boundTerm dom z) z) →
    D B Γ (appendGraph joined source suffix) →
    D B Γ (matrixColumnReport false M input (suc depth) lifted leftImage) →
    D B Γ (matrixColumnReport false M input (suc depth) whole wholeImage) →
    D B Γ (parserGraph (suc image) leftImage) →
    D B Γ (parserGraph (suc exported) wholeImage) →
    D B Γ (appendGraph exported image suffix)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendTargetsV1
