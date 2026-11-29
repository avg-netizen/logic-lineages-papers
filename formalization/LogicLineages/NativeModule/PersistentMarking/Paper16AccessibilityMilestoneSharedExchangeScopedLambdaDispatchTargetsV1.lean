module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaBodyCallbackTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

/-! The physical lambda callback before specializing its window to the
original lexical implementation. All old-stack and target-address
coordinates are carried through both framed and zero-stack cases. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScopedLambdaDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)
open Paper16AccessibilityMilestoneSharedExchangeBetaBodyCallbackTargetsV2 (LambdaCallbackAt LambdaCallbackReports)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1 (LambdaBetaArgument)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn typedOn instantiated)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def NormalizedEmptyLambdaAt (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : Program 3) (i cv TV Va : Program 1) (M : Program 5) : Prop :=
  ∀ (σ ρ : Ty) (α : Type) (Γ : List (Formula α))
    (n q y dst parsed address arg body selected : OTerm α) (goal : Formula α),
    let B := sourceBody A.presentation c
    let dom : OTerm α := numeral (typeCode (formulaType σ))
    let cod : OTerm α := numeral (typeCode (formulaType ρ))
    LambdaCallbackReports Q i cv TV B Γ σ ρ n q y dst dst body selected →
    LambdaBetaArgument i Va Q B Γ dst parsed dom address arg →
    Nonempty (Derivation B Γ (observed M dst dom cod arg (lambdaTerm dom body) (suc selected))) →
    LambdaCallbackAt A c P σ ρ Γ n address z y goal →
    Nonempty (Derivation B Γ goal)

def NormalizedFramedLambdaAt (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q L : Program 3) (i cv TV Va : Program 1) (H : Program 2) (M : Program 5) : Prop :=
  ∀ (σ ρ : Ty) (α : Type) (Γ : List (Formula α))
    (n q y src dst parsed address arg bare body image fn selected : OTerm α) (goal : Formula α),
    let B := sourceBody A.presentation c
    let dom : OTerm α := numeral (typeCode (formulaType σ))
    let cod : OTerm α := numeral (typeCode (formulaType ρ))
    LambdaCallbackReports Q i cv TV B Γ σ ρ n q y src dst body selected →
    LambdaBetaArgument i Va Q B Γ dst parsed dom address arg →
    G B Γ (checkedFrame i) (suc z) ![frameTerm src dst bare] →
    G B Γ (stackMatrixSeed H) (suc image) ![bare,z,lambdaTerm dom body] →
    G B Γ L (suc fn) ![dst,rawCons dom cod,image] →
    Nonempty (Derivation B Γ (observed M dst dom cod arg fn (suc selected))) →
    LambdaCallbackAt A c P σ ρ Γ n address (frameTerm src dst bare) y goal →
    Nonempty (Derivation B Γ goal)

def LiteralLambdaBinderAt (B : Positive (Fin 1)) (Q : Program 3) : Prop :=
  ∀ (σ ρ : Ty) (α : Type) (Γ : List (Formula α)) (ctx binder body : OTerm α),
    Nonempty (Derivation B Γ
      (windowAt Q ctx (numeral (typeCode (formulaType (.arrow σ ρ)))) (lambdaTerm binder body))) →
    Nonempty (Derivation B Γ (eqn binder (numeral (typeCode (formulaType σ)))))

def OpenScopedLambdaDispatch : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (Q L : Program 3) (i cv TV Va head : Program 1) (H argProgram : Program 2) (M : Program 5),
    let B := sourceBody A.presentation c
    let P := admittedStack A.scalar A.contextGuard A.least (stackMatrixFrameSeed H) head argProgram
    A.scalar = i → A.least = L → i = finiteScalar (addressScalar cv TV Q L) (finiteCodes W) →
    CarrierShapeCases A c Q → LiteralLambdaBinderAt B Q →
    NormalizedEmptyLambdaAt A c P Q i cv TV Va M →
    NormalizedFramedLambdaAt A c P Q L i cv TV Va H M →
  ∀ (σ ρ : Ty) (α : Type) (Γ : List (Formula α))
    (n e q r u y dst parsed fn arg selected : OTerm α) (goal : Formula α),
    let dom : OTerm α := numeral (typeCode (formulaType σ))
    let cod : OTerm α := numeral (typeCode (formulaType ρ))
    Nonempty (Derivation B Γ (carrierOn A c q)) →
    Nonempty (Derivation B Γ (typedOn A (.arrow σ ρ) q)) →
    Nonempty (Derivation B Γ (atom neutralSource q).not) →
    Nonempty (Derivation B Γ (instantiated P e q r)) →
    Nonempty (Derivation B Γ (rawDepthAt (suc n) q)) →
    G B Γ i (suc z) ![q] →
    Nonempty (Derivation B Γ (addressReport r dst (rawCons dom cod) fn)) →
    Nonempty (Derivation B Γ (addressReport y dst cod selected)) →
    G B Γ i (suc z) ![y] → G B Γ TV (suc z) ![dom] →
    LambdaBetaArgument i Va Q B Γ dst parsed dom u arg →
    Nonempty (Derivation B Γ (observed M dst dom cod arg fn (suc selected))) →
    LambdaCallbackAt A c P σ ρ Γ n u e y goal →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScopedLambdaDispatchTargetsV1
