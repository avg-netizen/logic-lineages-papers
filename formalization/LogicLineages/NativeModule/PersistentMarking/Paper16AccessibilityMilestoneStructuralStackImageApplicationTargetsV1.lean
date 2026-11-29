module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDestinationScalarTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxImageTransportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendTargets

/-! Extract and use the actual canonical operands of an observed matrix application image. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph hasLeastOn)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (ParentTypeEvidence)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (φ : Formula α) :=
  Nonempty (Derivation B Γ φ)

def JoinedWindowMinimum : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV M : Program 1) (E : Program 4)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α),
    let C := measuredStrictCover V TV M
    let Q := joinedAuxiliaryWindow s base T V TV M
    D B Γ (windowAt Q ctx ty raw) → D B Γ (hasLeastOn C E s ctx ty raw)

def ImageApplicationCanonicalIntro : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV M cv tv : Program 1) (codes : List Nat),
    let C := measuredStrictCover V TV M
    let Q := joinedAuxiliaryWindow s base T V TV M
    let Base := joinedBiAuxBase s X base T V TV M
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let i := finiteScalar (addressScalar cv tv Q L) codes
    CanReverse Base →
    WindowEndpoints Q E →
    Preserves E (packedLeastOn C E s) →
    MemoSelectedReports C s Base →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod fn arg f a selected : OTerm α),
      let arrow := rawCons dom cod
      let qf := addressTerm ctx arrow f
      let qa := addressTerm ctx dom a
      let out := addressTerm ctx cod selected
      ParentTypeEvidence s T TV B Γ dom cod →
      G B Γ cv (suc z) ![ctx] →
      G B Γ tv (suc z) ![arrow] →
      G B Γ tv (suc z) ![dom] →
      D B Γ (literalMembership codes arrow) →
      D B Γ (literalMembership codes dom) →
      D B Γ (windowAt Q ctx cod selected) →
      G B Γ L (suc selected) ![ctx,cod,auxiliaryTerm dom cod fn arg] →
      D B Γ (leastOnGraph C E s ctx arrow fn f) →
      D B Γ (leastOnGraph C E s ctx dom arg a) →
      G B Γ i (suc z) ![qf] ∧ G B Γ i (suc z) ![qa] ∧
      G B Γ L (suc f) ![ctx,arrow,fn] ∧ G B Γ L (suc a) ![ctx,dom,arg] ∧
      G B Γ (applicationGuard i L) (suc z) ![qf,qa,out]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationTargetsV1
