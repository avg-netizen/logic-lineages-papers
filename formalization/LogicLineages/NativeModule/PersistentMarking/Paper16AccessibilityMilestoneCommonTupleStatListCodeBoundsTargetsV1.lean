module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof

/-! The original dense tape code is below its literal sparse repacking.
These bounds connect actual parsed argument counts to original raw owner caps. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def OpenDenseSparseCellBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n head tail : OTerm α),
    D B Γ (consGraph n head tail) → D B Γ (ltF n (suc (rawCons head tail)))
def OpenRepackLowerBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw scratch : OTerm α),
    D B Γ (repackGraph raw scratch) → D B Γ (ltF scratch (suc raw))
def OpenPositiveParsedCountBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw scratch count : OTerm α),
    D B Γ (positiveGraph raw scratch) → D B Γ (unary poolLength count scratch) →
    D B Γ (ltF count (suc raw))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsTargetsV1
