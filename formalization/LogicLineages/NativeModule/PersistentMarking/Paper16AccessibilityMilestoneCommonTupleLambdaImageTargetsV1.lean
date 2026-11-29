module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstanceTypingTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2

/-! Actual admitted lambda instances keep carrier, type and non-neutrality.
The separate original beta/body continuation is not asserted here. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaImageTargetsV1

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

open PositiveArithmeticOperators ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)

def Holds (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) : Prop :=
  Nonempty (Derivation B Γ f)

def SelectedMatrixLambdaHeader : Prop :=
  ∀ (s : Settings) (C : Program 3) (Base : Program 4) (H : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (env depth dom child image ctx ty selected : OTerm α),
    Holds B Γ (programGraph (stackMatrixSeed H) (suc image) ![env,depth,lambdaTerm dom child]) →
    Holds B Γ (programGraph (memoFilteredLeast C Base s) (suc selected) ![ctx,ty,image]) →
    Holds B Γ (unary cellHead (numeral 2) selected)

def MappedLambdaImageNotNeutral : Prop :=
  ∀ (s : Settings) (C : Program 3) (Base : Program 4) (H : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (env depth dom child image ctx ty selected r : OTerm α),
    Holds B Γ (programGraph (stackMatrixSeed H) (suc image) ![env,depth,lambdaTerm dom child]) →
    Holds B Γ (programGraph (memoFilteredLeast C Base s) (suc selected) ![ctx,ty,image]) →
    Holds B Γ (addressReport r ctx ty selected) →
    Holds B Γ (atom neutralSource r).not

def AdmittedLambdaOutput : Prop :=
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
      D A.presentation c Γ (atom neutralSource q).not →
      D A.presentation c Γ (instantiated P e q r) →
      D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (typedOn A τ r) ∧
        D A.presentation c Γ (atom neutralSource r).not

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaImageTargetsV1
