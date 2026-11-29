module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramCanonicalTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)

/-- Construct the beta target from the actual successful canonical instance
and its original typing, syntax and least reports. The guarded application
and direct beta hop are produced by the installed checkers. -/
def CanonicalBetaTarget : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C : Program 3) (U rawBase base : Program 2)
    (leaves : Nat → Program 3) (other : Program 3) (rawT V T : Program 1),
    let leaf := withBetaLeaf V U leaves
    let Z := strictSealedWindow C s base T
    let old := coveredMemoWindow C s rawBase rawT V
    A.raw = guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T) →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α))
      (x u ctx dom cod fn arg body r before after : OTerm α),
    let q := auxiliaryTerm dom cod fn arg
    let w := addressTerm ctx cod after
    D A.presentation c Γ (addressReport x ctx (rawCons dom cod) fn) →
    D A.presentation c Γ (addressReport u ctx dom arg) →
    D A.presentation c Γ (unary A.scalar (suc z) x) →
    D A.presentation c Γ (unary A.scalar (suc z) u) →
    D A.presentation c Γ (unary A.scalar (suc z) w) →
    D A.presentation c Γ (unary A.contextGuard (suc z) ctx) →
    D A.presentation c Γ (unary A.typeGuard (suc z) cod) →
    D A.presentation c Γ (eqn fn (rawLambdaTerm dom body)) →
    D A.presentation c Γ (programGraph U (suc r) ![arg,body]) →
    D A.presentation c Γ (unary V (suc z) q) →
    D A.presentation c Γ (unary V (suc z) r) →
    D A.presentation c Γ (windowAt old ctx cod q) →
    D A.presentation c Γ (windowAt old ctx cod r) →
    D A.presentation c Γ (windowAt Z ctx cod q) →
    D A.presentation c Γ (windowAt Z ctx cod r) →
    D A.presentation c Γ (programGraph A.least (suc before) ![ctx,cod,q]) →
    D A.presentation c Γ (programGraph A.least (suc after) ![ctx,cod,r]) →
    D A.presentation c Γ (betaTarget (betaProgram A U) x u w)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramCanonicalTargetsV1
