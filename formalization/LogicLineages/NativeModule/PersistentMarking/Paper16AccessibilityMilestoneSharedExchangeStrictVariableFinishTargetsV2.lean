module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildTargetsV4
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets

/-! One certified strict body image gives the original positive edge,
and preserves the real searched beta target through the arbitrary scope. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableFinishTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (RootMatrixMode RootMatrixTape)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def StrictZeroMatrixReplayAt (B : Positive (Fin 1)) (Va : Program 1) (Q M : Program 3)
    (raw : Program 5) (C : Program 4) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (arg src ctx ty a inner b left right parsed : OTerm α) (goal : Formula α),
    D B Γ (matrixContextAt C arg z src ctx) →
    D B Γ (parserGraph (suc parsed) ctx) →
    RootMatrixMode B Γ arg true →
    RootMatrixTape B Γ Va Q M raw arg z src ctx ty a inner b left right →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fresh : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ raw (suc z) ![ctx.relabel j,ty.relabel j,left.relabel j,fresh,right.relabel j] →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenStrictVariableFinish : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (bt : Program 3) (c : Nat) (Va : Program 1) (Q M : Program 3) (C : Program 4),
    let B := sourceBody A.presentation c
    StrictZeroMatrixReplayAt B Va Q M A.raw C →
    ∀ (α : Type) (Γ : List (Formula α))
      (y u w src ctx param ty arg a inner b left right before after parsed : OTerm α) (goal : Formula α),
      let w' := addressTerm ctx ty after
      D B Γ (matrixContextAt C arg z src ctx) →
      D B Γ (parserGraph (suc parsed) ctx) →
      D B Γ (atom freeSource u) →
      D B Γ (addressReport u ctx param arg) →
      D B Γ (addressReport w ctx ty before) →
      D B Γ (unary A.contextGuard (suc z) ctx) →
      D B Γ (unary A.typeGuard (suc z) ty) →
      D B Γ (unary A.scalar (suc z) w') →
      RootMatrixTape B Γ Va Q M A.raw arg z src ctx ty a inner b left right →
      G B Γ A.least (suc before) ![ctx,ty,left] →
      G B Γ A.least (suc after) ![ctx,ty,right] →
      D B Γ (betaTarget bt y u w') →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (betaTarget bt (y.relabel j) (u.relabel j) (w'.relabel j)) →
        D B Δ (edge A.presentation false c (w.relabel j) (w'.relabel j)) →
        D B Δ (goal.relabel j)) →
      D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableFinishTargetsV2
