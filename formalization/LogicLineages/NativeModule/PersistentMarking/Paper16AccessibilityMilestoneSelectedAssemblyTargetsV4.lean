module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV12
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2

/-! Exact OpenRows assembly over abstract P/Q. This separates proof composition
from concrete machine reduction; all retained rows still come from scoped V11, retaining V10 machine definitions. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV4

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.SourcePresentation (Data sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalProbeTargets (typedAt typeCode)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalLiteralJoinedBetaOutcomeProof (BetaOutcomeAt)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow TypedCarrierComputability)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (Data)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typedAt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open ID1Completion.InternalAccessibilityRules (carrier edge)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open Paper16AccessibilityMilestoneTargetsV2 (TypedCarrierComputability AllTerms)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)


variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

open Paper16AccessibilityMilestoneSelectedProgramsTargetsV12 (RemainingRows)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10 (SuppliedBetaRows)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (DepthRows)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (RankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (BagTotalRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1 (BagAccessRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (BelowRows)
open Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1 (StructuralShapeRow)
open Paper16AccessibilityMilestoneBoundStepTargetsV2 (BoundStep)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneOpenRowsTargetsV4 (OpenRows)

/-- Exact original pushBound field, with P kept abstract. -/
def BinderPushRow (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (σ ρ : Ty), σ ∈ K → ρ ∈ K →
    ∀ (α : Type) (Γ : List (Formula α)) (u e s b w : OTerm α) (goal : Formula α),
  D A.presentation c Γ (pushed P (formulaType σ) u e s) →
  D A.presentation c Γ (carrierOn A c b) →
  D A.presentation c Γ (atom P.bound b) →
  D A.presentation c Γ (typedOn A ρ b) →
  D A.presentation c Γ (instantiated P s b w) →
  (ρ = σ → D A.presentation c (eqn w u :: Γ) goal) →
  (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (b' : OTerm β),
    (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
    D A.presentation c Δ (carrierOn A c b') →
    D A.presentation c Δ (atom P.bound b') →
    D A.presentation c Δ (typedOn A ρ b') →
    D A.presentation c Δ (instantiated P (e.relabel j) b' (w.relabel j)) →
    D A.presentation c Δ (goal.relabel j)) →
  D A.presentation c Γ goal

def AssembleRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) (bt : Program 3),
    P.bound = boundSource →
    DepthRows A c P → StackBoundaryRows A c P → RankLabelRows A c P Q N →
    BagTotalRows A c P Q → BagAccessRows A c P Q → BelowRows A c P Q N →
    BoundStep A c → LambdaStep A c → StructuralShapeRow A c P →
    SuppliedBetaRows A L₀ U c bt → BinderPushRow A c P →
    RemainingRows A L₀ U c P Q N bt → OpenRows A L₀ U c P Q N bt

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV4
