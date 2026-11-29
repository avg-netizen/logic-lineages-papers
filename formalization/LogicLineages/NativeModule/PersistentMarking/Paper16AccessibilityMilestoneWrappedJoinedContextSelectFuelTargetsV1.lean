module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1

/-! The original literal tag-2 certificate fits the actual wrapped loop at
the local budget when its Select lookup and typed prefix are observed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenContextSelectFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r payload f ann label bs es flag index domainTape code tail picked n cap bound : OTerm α)
    (extra : Bool) (domains : List Ty) (τ : Ty),
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domainTape]))) →
    D B Γ (eqn q (labelOutput f ann (suc label) bs es)) →
    D B Γ (ltF flag (numeral 2)) →
    D B Γ (parserGraph (suc code) (if extra then es else bs)) →
    D B Γ (dropGraph (suc tail) index code) →
    D B Γ (eqn domainTape (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ picked domains)) →
    D B Γ (ltF q (suc n)) → D B Γ (ltF r (suc n)) → D B Γ (ltF n (suc cap)) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) →
    D B Γ (ltF w (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelTargetsV1
