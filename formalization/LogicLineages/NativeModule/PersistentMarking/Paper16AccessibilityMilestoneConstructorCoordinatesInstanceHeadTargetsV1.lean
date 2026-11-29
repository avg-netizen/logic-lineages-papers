module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceHeadTargetsV1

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

/-- The output carrier, typing and constructor part of instHead on the
actual admitted stack and current selected least. The universal
backward argument part of instHead is a separate remaining proof. -/
def AdmittedConstructorOutput : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C Q : Program 3) (Base : Program 4) (H : Program 2) (c : Nat),
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W) →
    CarrierShapeCases A c Q → CarrierTypingCases A c →
    ∀ (τ : Ty) (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
      let P := admittedStack A.scalar A.contextGuard A.least (stackMatrixFrameSeed H) constructorHead
        (constructorArgument A.scalar (guardedChildLeast Q A.least) (K.map encodeTy))
      D A.presentation c Γ (carrierOn A c q) →
      D A.presentation c Γ (typedOn A τ q) →
      D A.presentation c Γ (atom P.head q) →
      D A.presentation c Γ (instantiated P e q r) →
      D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (typedOn A τ r) ∧
        D A.presentation c Γ (atom P.head r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceHeadTargetsV1
