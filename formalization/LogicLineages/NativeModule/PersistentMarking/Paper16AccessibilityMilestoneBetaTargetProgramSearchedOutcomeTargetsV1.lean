module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualChildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAddressedChildReportsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary hopCodeTerm)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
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
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Recover the original raw graph and both least tapes at the
exact coordinates of a held physical hop. Its literal certificate
payload supplies the raw parts independently of the decoded address fields. -/
def SearchedLiteralHop : Prop :=
  ∀ (cv tv : Program 1) (R : Program 5) (L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (t y ctx ty before after certificateAfter q witness r : OTerm α),
    Nonempty (Derivation B Γ (addressReport t ctx ty before)) →
    Nonempty (Derivation B Γ (addressReport y ctx ty after)) →
    Nonempty (Derivation B Γ (programGraph (NumberedWindowInternalLiteralAddressedChildReportsProof.hop cv tv R L)
      (suc z) ![t,hopCodeTerm certificateAfter q witness r,y])) →
    Nonempty (Derivation B Γ (programGraph R (suc z) ![ctx,ty,q,witness,r])) ∧
      Nonempty (Derivation B Γ (programGraph L (suc before) ![ctx,ty,q])) ∧
      Nonempty (Derivation B Γ (programGraph L (suc after) ![ctx,ty,r]))

/-- The exact frozen target/outcome bridge at the concrete searched beta program. -/
def SearchedTargetOutcome (A : InstalledWindow S K W) (L₀ C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (betaTarget (searchedBeta A C s U) x u w) →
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
def SearchedTargetOutcomeOnLiteralWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C AW L₀ : Program 3) (U rawBase base : Program 2)
    (leaf : Nat → Program 3) (other : Program 3) (rawT V T : Program 1),
    A.raw = guardedRaw (strictDualRaw C s (withBetaLeaf V U leaf) other rawBase base rawT V T) →
    A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard AW A.least) (finiteCodes W) →
    ∀ c : Nat, SearchedTargetOutcome A L₀ C s U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1
