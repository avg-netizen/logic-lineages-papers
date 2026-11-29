module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Bounds for the literal index and domain fields of an original positive
Select. The index bound retains the actual nonzero drop graph. The domain
bound uses the original typed Select prefix and its literal raw term. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenSelectDropIndexBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (index code tail : OTerm α),
    D B Γ (dropGraph (suc tail) index code) → D B Γ (ltF index code)

def OpenSelectPrefixDomainsBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f label bs es picked : OTerm α) (τ : Ty) (domains : List Ty),
    D B Γ (ltF (numeral (pack (domains.map encodeTy)))
      (suc (rawSelectPrefixTerm f label bs es τ picked domains)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1
