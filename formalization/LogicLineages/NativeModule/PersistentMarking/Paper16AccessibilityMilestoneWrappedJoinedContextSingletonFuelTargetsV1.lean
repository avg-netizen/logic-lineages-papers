module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonTargets

/-! The original one-hop certificate fits the existing Stat path fuel
when the actual raw witness has its required bound. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)

def OpenContextSingletonFuel : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r dst cap W fuel : OTerm α),
    D B Γ (ltF q cap) → D B Γ (ltF r cap) →
    D B Γ (ltF w (suc W)) →
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc dst) ![ctx,ty,r]) →
    D B Γ (unary wrappedWitnessProgram W cap) →
    D B Γ (unary statPathFuel fuel cap) →
    D B Γ (ltF (singletonCertificate dst q w r) fuel)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelTargetsV1
