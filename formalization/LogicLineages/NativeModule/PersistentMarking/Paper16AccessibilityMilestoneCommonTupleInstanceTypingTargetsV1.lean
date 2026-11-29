module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceHeadTargetsV1

/-! The carrier and type portion of every actual admitted instance,
without a constructor-head hypothesis. This supplies the first two
output conjuncts of original instLambda; non-neutrality remains separate. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstanceTypingTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn typedOn instantiated)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

def AdmittedTypedOutput : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (Q : Program 3) (H : Program 2) (c : Nat),
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W) →
    CarrierTypingCases A c →
    ∀ (τ : Ty) (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
      let P := admittedStack A.scalar A.contextGuard A.least (stackMatrixFrameSeed H) constructorHead
        (constructorArgument A.scalar (guardedChildLeast Q A.least) (K.map encodeTy))
      D A.presentation c Γ (carrierOn A c q) →
      D A.presentation c Γ (typedOn A τ q) →
      D A.presentation c Γ (instantiated P e q r) →
      D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (typedOn A τ r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstanceTypingTargetsV1
