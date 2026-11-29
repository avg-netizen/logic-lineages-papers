module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualChildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram betaCertificate)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Eliminate the beta graph without hiding its calculated certificate. -/
def PhysicalCertificateRows (A : InstalledWindow S K W) (U : Program 2) (c : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (x u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (betaTarget (betaProgram A U) x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (t hd : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (accepts (windowApp A) (x.relabel j) (u.relabel j) t) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c t (w.relabel j)) →
      D A.presentation c Δ (programGraph (betaCertificate U) hd ![x.relabel j,u.relabel j,w.relabel j]) →
      D A.presentation c Δ (programGraph (windowHop A) (suc z) ![t,hd,w.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

/-- The exact frozen target/outcome bridge at the concrete tag-6 program. -/
def TargetOutcome (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (betaTarget (betaProgram A U) x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (t ctx result dom cod fn arg sc st after q r d e f a bind body : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (accepts (windowApp A) (x.relabel j) (u.relabel j) t) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c t (w.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) (x.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) (u.relabel j)) →
      D A.presentation c Δ
        (parsedApplicationInputs (x.relabel j) (u.relabel j) ctx result dom cod fn arg) →
      AlignedBetaRow L₀ A.least U (sourceBody A.presentation c) Δ
        ctx dom cod fn arg sc st after q r d e f a bind body (w.relabel j) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

/-- Only the physical least, scalar and raw checker equations are needed. -/
def TargetOutcomeOnLiteralWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C AW L₀ : Program 3) (U rawBase base : Program 2)
    (leaf : Nat → Program 3) (other : Program 3) (rawT V T : Program 1),
    A.raw = guardedRaw (strictDualRaw C s (withBetaLeaf V U leaf) other rawBase base rawT V T) →
    A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard AW A.least) (finiteCodes W) →
    ∀ c : Nat, TargetOutcome A L₀ U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeTargetsV1
