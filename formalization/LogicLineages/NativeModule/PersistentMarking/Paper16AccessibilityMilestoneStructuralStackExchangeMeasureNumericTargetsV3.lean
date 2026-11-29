module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeDefinitions

/-! Numeric agreement for the actual measure and source exchange used in the joined window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasureNumericTargetsV3

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxExchangeMemoStepTargets (TermSyntaxCalibrated)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalFactoredCoverTargets (TermMeasureCalibrated)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalSparseScalarEdge (exchangeTape)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

def ActualStructuralMeasureFit : Prop :=
  ∀ fallback : Program 1, TermMeasureCalibrated fallback →
    TermMeasureCalibrated (chosenMeasure (namedMeasureBase (actualTermMeasure fallback)))

def ActualStructuralRawMeasureInvariance : Prop :=
  ∀ (s : Settings) (Decl V Va fallback : Program 1),
    DeclarationTypeFit Decl → ExchangeSyntaxFit true V →
    TermSyntaxCalibrated Va → TermMeasureCalibrated fallback →
    ∀ a b : Nat,
      let X := exchangeColumn true V (literalHeadExchange s.equivalentHeads) Decl rawExchangeBag
      let M := chosenMeasure (namedMeasureBase (actualTermMeasure fallback))
      evaluate (biAuxRawMemo X Va) (List.Vector.ofFn (exchangeTape a b)) = 1 →
      evaluate M (a ::ᵥ nil) = evaluate M (b ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasureNumericTargetsV3
