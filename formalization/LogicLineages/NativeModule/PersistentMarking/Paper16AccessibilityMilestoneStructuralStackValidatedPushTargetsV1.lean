module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV2

/-! The push retains an accepted argument and validates the old lexical frame. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
  (frameOn framePush previousSource frameTerm)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1 (framedStack)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def previousFrameCheck : Program 4 :=
  branch (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)

def previousContextCheck (cv : Program 1) : Program 4 :=
  .composition cv (fun _ : Fin 1 => previousSource)

def validatedPush (scalar cv : Program 1) : Program 4 :=
  conjunction framePush (conjunction (frameOn scalar 1)
    (conjunction previousFrameCheck (previousContextCheck cv)))

def validatedStack (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) : StackPrograms :=
  { framedStack scalar least seed head argument with push := validatedPush scalar cv }

def ValidatedStackBoundary : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (seed : Program 2) (head : Program 1) (argument : Program 2),
    StackBoundaryRows A c (validatedStack A.scalar A.contextGuard A.least seed head argument)

def ValidatedPushCanonical : Prop :=
  ∀ (scalar cv : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u e s : OTerm α) (goal : Formula α),
    G B Γ (validatedPush scalar cv) (suc z) ![ty,u,e,s] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dst uty uRaw : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      G B Δ scalar (suc z) ![u.relabel j] →
      G B Δ cv (suc z) ![dst] →
      Nonempty (Derivation B Δ (addressReport (u.relabel j) dst uty uRaw)) →
      Nonempty (Derivation B Δ (eqn (ty.relabel j) uty)) →
      Nonempty (Derivation B Δ (eqn (e.relabel j) z)) →
      Nonempty (Derivation B Δ (eqn (s.relabel j) (frameTerm (rawCons (ty.relabel j) dst)
        dst (rawCons (rawCons (ty.relabel j) (u.relabel j)) z)))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (src dst oldTo bare uty uRaw : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      G B Δ scalar (suc z) ![u.relabel j] →
      G B Δ cv (suc z) ![src] →
      Nonempty (Derivation B Δ (addressReport (u.relabel j) dst uty uRaw)) →
      Nonempty (Derivation B Δ (eqn (ty.relabel j) uty)) →
      Nonempty (Derivation B Δ (eqn oldTo dst)) →
      Nonempty (Derivation B Δ (eqn (e.relabel j) (frameTerm src oldTo bare))) →
      Nonempty (Derivation B Δ (eqn (s.relabel j) (frameTerm (rawCons (ty.relabel j) src)
        dst (rawCons (rawCons (ty.relabel j) (u.relabel j)) bare)))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def ValidatedPushZero : Prop :=
  ∀ (scalar cv : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u dst raw : OTerm α),
    G B Γ scalar (suc z) ![u] →
    G B Γ cv (suc z) ![dst] →
    Nonempty (Derivation B Γ (addressReport u dst ty raw)) →
    G B Γ (validatedPush scalar cv) (suc z)
      ![ty,u,z,frameTerm (rawCons ty dst) dst (rawCons (rawCons ty u) z)]

def ValidatedPushPositive : Prop :=
  ∀ (scalar cv : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u src dst bare raw : OTerm α),
    G B Γ scalar (suc z) ![u] →
    G B Γ cv (suc z) ![src] →
    Nonempty (Derivation B Γ (addressReport u dst ty raw)) →
    G B Γ (validatedPush scalar cv) (suc z)
      ![ty,u,frameTerm src dst bare,frameTerm (rawCons ty src) dst (rawCons (rawCons ty u) bare)]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
