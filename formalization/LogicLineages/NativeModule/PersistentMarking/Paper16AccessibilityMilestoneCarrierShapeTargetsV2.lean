module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNormalizedAuxSyntaxProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

/-! Frozen targets: the shape split of scalar carriers (row D1 of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`, round-6 M9 root
part; `lem:arithmetic-accessibility`; Fable D, 28 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableD/CARRIER-SHAPE-SOURCE-MAP.md`).

Printed: "every auxiliary term is a variable, an abstraction, a bottom, a constructor term or an
application". Internally: the least representative `k` of every scalar carrier is literally
`rawCons (numeral tag) (packedBody fields)` for one of the seven header patterns of
`NumberedWindowInternalCoverSelectedValidityTargets.layout`
(`(0,2) (1,2) (2,2) (3,1) (4,2) (5,5) (6,4)`), with its fields reported by the physical
selectors. The syntax bit of the installed window is the value of the syntax leaf on every
non-auxiliary row, and that leaf was an existence witness; the repair is the legacy dispatch
front `selectedValidity V₀ = conjunction V₀ (headerAny layout)` (the leaf's seven-way header
dispatch made visible, each tag's content check left to `V₀`), placed under the free-variable
front of Fable B2 so that K1 is re-closed by instantiation.

* `HeaderedSyntaxLeaf V` — the open law as a property of a syntax program: an accepted key
  exhibits one of the seven headers (object disjunction `headersAt layout`).
* `shapeFrontSyntax TV V₀ = variableFrontSyntax TV (selectedValidity V₀)`;
  `ShapeFrontSyntaxCalibrated` (all-input calibration preserved), `OpenShapeFrontSyntax`
  (it is a headered leaf, for an arbitrary `V₀`).
* `UnitAuxSyntaxHeaders` — the installed syntax program `unitAuxSyntax V TV` over a headered
  leaf is headered (auxiliary rows carry header `(6,4)`; every other row is the leaf's).
* `CarrierShapeCases A c Q` — D1 for the scalar carriers of a window with window program `Q`:
  an arbitrary goal follows from the seven literal cases, each with the address report, the
  window and self-least reports, the header report, the ordered field reports and the packing
  equation of the least representative.
* `CarrierShapeCasesOnJoinedWindow` — D1 from the installed scalar code on a joined window whose
  syntax leaf is headered.

Not claimed: anything about the *fields* (types of fields, child addresses — row D2); that the
window of `FrontLiteralWindowRows` has a headered syntax leaf (its leaf is
`variableFrontSyntax tv V₀` with opaque `V₀`; a re-selection at `shapeFrontSyntax tv V₀` is
needed); the recognizers `freeSource`/`bottomSource` (those also test the stored type). -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.SourcePresentation
open ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (TermSyntaxCalibrated)
open NumberedWindowInternalCoverLambdaSyntaxRowTargets (TypeSyntaxCalibrated)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt headersAt layout selectedValidity)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports packedBody)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)

/-- A syntax program whose acceptance exhibits one of the seven node headers. -/
def HeaderedSyntaxLeaf (V : Program 1) : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (k : OTerm α),
    Nonempty (Derivation body Γ (unary V (suc z) k)) →
    Nonempty (Derivation body Γ (headersAt layout k))

/-- The syntax leaf with the free-variable front over the seven-way header dispatch. -/
def shapeFrontSyntax (TV V₀ : Program 1) : Program 1 :=
  variableFrontSyntax TV (selectedValidity V₀)

/-- Both fronts preserve the all-input calibration of the syntax leaf. -/
def ShapeFrontSyntaxCalibrated : Prop :=
  ∀ TV V₀ : Program 1, TypeSyntaxCalibrated TV → TermSyntaxCalibrated V₀ →
    TermSyntaxCalibrated (shapeFrontSyntax TV V₀)

/-- The front-tested leaf is headered, for an arbitrary inner leaf and type program. -/
def OpenShapeFrontSyntax : Prop :=
  ∀ TV V₀ : Program 1, HeaderedSyntaxLeaf (shapeFrontSyntax TV V₀)

/-- The installed syntax program over a headered leaf is headered. -/
def UnitAuxSyntaxHeaders : Prop :=
  ∀ V TV : Program 1, HeaderedSyntaxLeaf V → HeaderedSyntaxLeaf (unitAuxSyntax V TV)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- D1. Every scalar carrier is one of the seven literal node shapes. -/
def CarrierShapeCases (A : InstalledWindow S K W) (c : Nat) (Q : Program 3) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α) (goal : Formula α),
    Nonempty (Derivation (sourceBody A.presentation c) Γ (carrier A.presentation false c q)) →
    (∀ (tag arity : Nat), (tag, arity) ∈ layout →
      ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty k : OTerm β)
        (fields : List (OTerm β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        Nonempty (Derivation (sourceBody A.presentation c) Δ
          (addressReport (q.relabel j) ctx ty k)) →
        Nonempty (Derivation (sourceBody A.presentation c) Δ (windowAt Q ctx ty k)) →
        Nonempty (Derivation (sourceBody A.presentation c) Δ
          (programGraph A.least (suc k) ![ctx, ty, k])) →
        Nonempty (Derivation (sourceBody A.presentation c) Δ (headerAt tag arity k)) →
        fields.length = arity →
        Reports (sourceBody A.presentation c) Δ k cellTail fields →
        Nonempty (Derivation (sourceBody A.presentation c) Δ
          (eqn k (rawCons (numeral tag) (packedBody fields)))) →
        Nonempty (Derivation (sourceBody A.presentation c) Δ (goal.relabel j))) →
    Nonempty (Derivation (sourceBody A.presentation c) Γ goal)

/-- D1 from the installed scalar code on a joined window with a headered syntax leaf. -/
def CarrierShapeCasesOnJoinedWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM : Program 1),
    A.scalar = finiteScalar
      (addressScalar A.contextGuard A.typeGuard
        (joinedAuxiliaryWindow s base Tg V A.typeGuard baseM) A.least)
      (finiteCodes W) →
    HeaderedSyntaxLeaf V →
    ∀ c : Nat, CarrierShapeCases A c (joinedAuxiliaryWindow s base Tg V A.typeGuard baseM)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
