module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1

/-! Exact source structural division at the chosen raw-depth program.
The row text is copied from the frozen structural induction interface. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalGraphComposition
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalAtomicRefinement (freeSource bottomSource)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2 (MemoTransportLaws)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepth)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms carrierOn typedOn depthAt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda windowApp)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def StructuralShapeRow (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (n q : OTerm α)
      (goal : Formula α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A τ q) →
    D A.presentation c (atom freeSource q :: Γ) goal →
    D A.presentation c (atom bottomSource q :: Γ) goal →
    D A.presentation c (atom P.bound q :: Γ) goal →
    D A.presentation c (atom P.head q :: Γ) goal →
    (∀ σ ρ : Ty, τ = .arrow σ ρ →
      D A.presentation c ((atom neutralSource q).not :: Γ) goal) →
    (∀ σ : Ty, (.arrow σ τ : Ty) ∈ K →
      ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (x u : OTerm β),
        (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
        D A.presentation c Δ (depthAt P (n.relabel j) x) →
        D A.presentation c Δ (carrierOn A c x) →
        D A.presentation c Δ (typedOn A (.arrow σ τ) x) →
        D A.presentation c Δ (depthAt P (n.relabel j) u) →
        D A.presentation c Δ (carrierOn A c u) →
        D A.presentation c Δ (typedOn A σ u) →
        D A.presentation c Δ (accepts (windowApp A) x u (q.relabel j)) →
        D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def ConcreteRawDepthShape : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X oldBase : Program 2) (T V baseM : Program 1),
    let cv := A.contextGuard
    let tv := A.typeGuard
    let Tg := selectedBiAuxType s T tv
    let C := measuredStrictCover V tv baseM
    let base := finiteResultBase s oldBase
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    A.scalar = finiteScalar (addressScalar cv tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    MemoTransportLaws C s Q Base →
    MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg tv →
    s.types = finiteCodes W →
    StoredTypeLeaf 0 2 base → StoredTypeLeaf 1 2 base → StoredTypeLeaf 3 1 base →
    ∀ (c : Nat) (P : StackPrograms),
      P.depth = rawDepth → P.bound = boundSource → P.head = constructorHead →
      CarrierShapeCases A c Q → CarrierTypingCases A c → GroundNotLambda A c →
      StructuralShapeRow A c P

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1
