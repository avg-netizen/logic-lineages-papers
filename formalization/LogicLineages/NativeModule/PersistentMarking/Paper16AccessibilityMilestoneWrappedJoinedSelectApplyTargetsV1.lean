module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1

/-! Open application checks for a physical Select prefix. The two original
operand programs and the actual raw parent retain their original inputs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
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
open Paper16AccessibilityMilestoneOptionApplicationV2 (candidateAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1 (selectApply checkSelectApply)
open Paper16AccessibilityMilestoneStructuralStackImageApplicationTargetsV2 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def SelectCandidateFromApplication : Prop :=
  ∀ (i : Program 1) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f a out : OTerm α),
    G B Γ (applicationGuard i L) (suc z) ![f,a,out] →
    G B Γ (candidateAddress L) out ![f,a]

def SelectApplyAtAccepted : Prop :=
  ∀ (i : Program 1) (L : Program 3) (fn arg : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α) (f a out : OTerm α),
    G B Γ fn f xs → G B Γ arg a xs →
    G B Γ (applicationGuard i L) (suc z) ![f,a,out] →
    G B Γ (selectApply L fn arg) out xs ∧ G B Γ (checkSelectApply i L fn arg) (suc z) xs

def SelectApplyAtPhysicalLeast : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV M cv tv : Program 1) (codes : List Nat),
    let C := measuredStrictCover V TV M
    let Q := joinedAuxiliaryWindow s base T V TV M
    let Base := joinedBiAuxBase s X base T V TV M
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let i := finiteScalar (addressScalar cv tv Q L) codes
    CanReverse Base → WindowEndpoints Q E → Preserves E (packedLeastOn C E s) →
    MemoSelectedReports C s Base →
    ∀ (fn arg : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (xs : Fin 5 → OTerm α) (ctx dom cod rawFn rawArg f a selected : OTerm α),
      let arrow := rawCons dom cod
      let raw := auxiliaryTerm dom cod rawFn rawArg
      let qf := addressTerm ctx arrow f
      let qa := addressTerm ctx dom a
      let out := addressTerm ctx cod selected
      ParentTypeEvidence s T TV B Γ dom cod →
      G B Γ cv (suc z) ![ctx] →
      G B Γ tv (suc z) ![arrow] → G B Γ tv (suc z) ![dom] →
      D B Γ (literalMembership codes arrow) → D B Γ (literalMembership codes dom) →
      D B Γ (windowAt Q ctx cod raw) →
      G B Γ L (suc selected) ![ctx,cod,raw] →
      G B Γ L (suc f) ![ctx,arrow,rawFn] → G B Γ L (suc a) ![ctx,dom,rawArg] →
      G B Γ fn qf xs → G B Γ arg qa xs →
      G B Γ (selectApply L fn arg) out xs ∧ G B Γ (checkSelectApply i L fn arg) (suc z) xs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyTargetsV1
