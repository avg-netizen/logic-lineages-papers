module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCell
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

/-! Frozen targets: a visible front test for lambda-tagged nodes on the intrinsic window leaf
(row `GroundNotLambda` of `Paper16AccessibilityMilestoneTypedRowsTargetsV2`,
`lem:arithmetic-accessibility`; Fable D, 27 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableD/GROUND-NOT-LAMBDA-SOURCE-MAP.md`).

The strict auxiliary window calls its leaf `base` on every non-auxiliary row, and on the
installed window that leaf is (under the variable front) a Primrec-realization witness of
`intrinsicWindow s ctx raw`. Numerically a node whose head cell is the lambda tag 2 is never
admitted at the ground type: its annotation is an arrow code (`pair dom cod + 1`), so the leaf
value is `0` or at least `2`, never `1 = code(ground) + 1`. `lambdaClipWindow base` makes that
visible: on a raw key whose head cell equals 2 it returns `base` unless `base` reports `1`, in
which case it returns `0`; on every other key it returns `base`.

The test reads the head cell only (`equalityTest ∘ ![cellHead, literal 1 2]`), not the full
header `header 2 2`: the neutral recognizer `neutralSource` of the typed rows rejects on the head
cell alone, so the row has no arity information to offer.

* `LambdaClipWindowCalibrated` — the all-input calibration `IntrinsicWindowCalibrated` is
  preserved (no type program is involved).
* `NoGroundLambdaLeaf base` — the open-term law as a property of a leaf program: a key whose
  head cell reports the numeral 2 never has leaf value `suc z`.
* `OpenLambdaClipWindow` — the clipped leaf has that property, for an arbitrary inner leaf.
* `VariableFrontKeepsNoGroundLambda` — the property passes through the free-variable front
  `variableFrontWindow T base` (whose header test rejects tag 2), so the clip may sit *inside*
  the variable front and K1 is re-closed by instantiation.

Not claimed: anything about lambda nodes of arrow type (the body window, the domain field);
any re-installation of the packet; `GroundNotLambda` itself (see
`Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2`). `branch control a b` is `a` on control
zero, `b` otherwise. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

/-- The head cell of the raw key is the lambda tag. -/
def lambdaTag : Program 1 := .composition equalityTest ![cellHead, literal 1 2]

/-- The leaf reports exactly one (the positive code of the ground type). -/
def reportsOne (base : Program 2) : Program 2 := .composition equalityTest ![base, literal 2 1]

/-- The leaf value with the report one replaced by the rejection code zero. -/
def clipOne (base : Program 2) : Program 2 := branch (reportsOne base) base (constantZero 2)

/-- The window leaf with the ground report removed on lambda-tagged keys. -/
def lambdaClipWindow (base : Program 2) : Program 2 :=
  branch (onRaw lambdaTag) base (clipOne base)

/-- The clip preserves the all-input calibration of the window leaf. -/
def LambdaClipWindowCalibrated : Prop :=
  ∀ (s : Settings) (base : Program 2),
    IntrinsicWindowCalibrated s base → IntrinsicWindowCalibrated s (lambdaClipWindow base)

/-- A window leaf that never reports the ground code on a key whose head cell is the lambda
tag. Arbitrary body, context and open terms. -/
def NoGroundLambdaLeaf (base : Program 2) : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx k : OTerm α),
    Nonempty (Derivation body Γ (unary cellHead (numeral 2) k)) →
    Nonempty (Derivation body Γ (programGraph base (suc z) ![ctx, k])) →
    Nonempty (Derivation body Γ ⊥)

/-- The clipped leaf never reports the ground code on a lambda-tagged key. -/
def OpenLambdaClipWindow : Prop :=
  ∀ base : Program 2, NoGroundLambdaLeaf (lambdaClipWindow base)

/-- The free-variable front keeps the property of its inner leaf. -/
def VariableFrontKeepsNoGroundLambda : Prop :=
  ∀ (T : Program 1) (base : Program 2),
    NoGroundLambdaLeaf base → NoGroundLambdaLeaf (variableFrontWindow T base)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2
