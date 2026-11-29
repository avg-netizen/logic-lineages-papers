module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierDefinitions

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicTickNumericProof

/-! Retain the actual selected raw call and both original least calls for one literal Stat child hop. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnCallsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)

def OpenStatOwnCalls : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (s : Settings) (base : Program 2)
    (T V TV M cv i : Program 1) (leaf : Nat → Program 3) (other C W L : Program 3)
    (Hraw : Program 2) (Qc : ConstructorPrograms),
    let Q := joinedAuxiliaryWindow s base T V TV M
    let old := selectedJoinedRaw s base T V TV M leaf (lambdaFallback other)
    let middle := fourHeadRaw cv TV i L (guardedChildLeast W L) K Hraw Qc old
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q w r x y : OTerm α),
      D B Γ (unary cv (suc z) ctx) → D B Γ (unary TV (suc z) ty) →
      StatStepEndpoints Q L i B Γ ctx ty q r x y →
      D B Γ (programGraph rootTest z ![q,w,r]) →
      D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc z) ![q,w,r]) →
      D B Γ (actualCalls (rawWithTarget i cv TV (nonStatRaw middle) L) L ctx ty x y q w r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnCallsTargetsV2
