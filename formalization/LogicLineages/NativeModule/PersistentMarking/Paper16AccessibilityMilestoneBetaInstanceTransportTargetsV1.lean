module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaTypedRawCasesProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameOpenPartsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaContextOwnRunProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameOpenPartsProof (LambdaParts)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowHop)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)

/-- At the actual head window, a direct step between non-neutral addresses
is driven by a contextual lambda body run. Keep both raw representatives
with their addressed least reports and the actual accepted body witness. -/
def HeadLambdaBodyStep : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other L₁ : Program 3),
    let leaf := withBetaLeaf Vb U (headFrontLeaf leaves)
    let O := headOther other
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    A.raw = selectedJoinedRaw s base Tg V A.typeGuard baseM leaf (lambdaFallback O) →
    A.least = guardedLeast (headerLeast L₁) →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α)) (x y : OTerm α) (goal : Formula α),
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom neutralSource y).not →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (ctx ty before after q w r d a inner e b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (addressReport (x.relabel j) ctx ty before) →
      D A.presentation c Δ (addressReport (y.relabel j) ctx ty after) →
      D A.presentation c Δ (programGraph A.least (suc before) ![ctx,ty,q]) →
      D A.presentation c Δ (programGraph A.least (suc after) ![ctx,ty,r]) →
      D A.presentation c Δ (windowAt Q ctx ty q) →
      D A.presentation c Δ (windowAt Q ctx ty r) →
      LambdaParts (sourceBody A.presentation c) Δ q w r d a inner e b →
      D A.presentation c Δ (bit (ownRun P (fullLambdaFallback O)) ![a,inner,b]) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTargetsV1
