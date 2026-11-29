module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsTargets

/-! Frozen target: a scalar carrier that fails the neutral test is literally a lambda node
(the positive lambda shape left open by `Paper16AccessibilityMilestoneTypedRowsTargetsV2`, whose
rows state the lambda class as `(atom neutralSource x).not`; branch 5 of field `shape` and the
premise of field `instLambda` of Fable C's `SubstitutionRows`; rows B6/B7 of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`;
`lem:arithmetic-accessibility`; Fable D, 28 November 2026).

`NonNeutralLambdaShape A c Q`: for a scalar carrier `q` with `(atom neutralSource q).not`, an
arbitrary goal follows from the one case in which the least representative of `q` is
`rawCons (numeral 2) (packedBody [dom, body])`, with the address report, the window and
self-least reports and the header report `headerAt 2 2`.

`NonNeutralLambdaShapeFromCases`: this follows from the shape split `CarrierShapeCases A c Q`
alone, for every installed window and window program — hence on the window of
`Paper16AccessibilityMilestoneShapeRowsTargetsV2.ShapeLiteralWindowRows`, which exports that
split.

Not claimed: anything about `dom` and `body` (the type equation `ty = arrow dom cod`, the body's
window in the pushed context — row D2); the converse. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.SourcePresentation
open ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- A carrier that fails the neutral test is a literal lambda node. -/
def NonNeutralLambdaShape (A : InstalledWindow S K W) (c : Nat) (Q : Program 3) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α) (goal : Formula α),
    Nonempty (Derivation (sourceBody A.presentation c) Γ (carrier A.presentation false c q)) →
    Nonempty (Derivation (sourceBody A.presentation c) Γ (atom neutralSource q).not) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty k dom body : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ
        (addressReport (q.relabel j) ctx ty k)) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ (windowAt Q ctx ty k)) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ
        (programGraph A.least (suc k) ![ctx, ty, k])) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ (headerAt 2 2 k)) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ
        (eqn k (rawCons (numeral 2) (packedBody [dom, body])))) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ (goal.relabel j))) →
    Nonempty (Derivation (sourceBody A.presentation c) Γ goal)

/-- The positive lambda shape from the shape split. -/
def NonNeutralLambdaShapeFromCases : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (Q : Program 3), CarrierShapeCases A c Q → NonNeutralLambdaShape A c Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeTargetsV2
