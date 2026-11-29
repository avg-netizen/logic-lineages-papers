module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanDefinitions

/-! Frozen targets, 28 November 2026. V3 adds the missing namespace opening for
`Positive` to the uncompiled V2 draft; all program and proposition text is unchanged. The depth program tests whether the third field of
the original address (its least raw representative) is below the supplied bound. This is
the raw-code-bound option in `fableC2/REMAINING-PREMISES.md`, request 3. `DepthRows` copies
fields `depthZero` and `depthTotal` of the frozen `OpenRows` verbatim. The stronger generic
totality statement needs no carrier premise. Recursive child bounds (`shape`, `instLambda`,
`instHead`), substitution programs and arithmetic accessibility are not asserted here. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalLessThan (ltTest)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms depthAt carrierOn)

def rawCoordinate : Program 2 := .composition rawLeast (fun _ : Fin 1 => .projection 1)

def rawDepth : Program 2 := .composition ltTest ![rawCoordinate, .projection 0]

def rawDepthAt {α : Type} (n q : OTerm α) : Formula α :=
  programGraph rawDepth (suc z) ![n, q]

def RawDepthZero : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    Nonempty (Derivation body Γ (rawDepthAt z q)) → Nonempty (Derivation body Γ ⊥)

def RawDepthTotal : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q : OTerm α)
    (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation body Δ (rawDepthAt (suc n) (q.relabel j))) →
      Nonempty (Derivation body Δ (goal.relabel j))) →
    Nonempty (Derivation body Γ goal)

structure DepthRows {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}
    (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop where
  depthZero : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D A.presentation c Γ (depthAt P z q) → D A.presentation c Γ ⊥
  depthTotal : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c q) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (depthAt P (suc n) (q.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def RawStackDepthRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (P : StackPrograms),
    P.depth = rawDepth → ∀ c : Nat, DepthRows A c P

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3
