module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! Frozen targets: a stored-type front on the intrinsic window leaf for bound-variable (tag 1)
and bottom (tag 3) nodes (`lem:arithmetic-accessibility`; map rows N4 (type of the bottom target),
D1/`shape` (`storedTypeFits` at tags 0, 1, 3 —
`verification/local-fable-trio-2026-11-27/fableD/CARRIER-SHAPE-SOURCE-MAP.md`); Fable D2,
28 November 2026).

The window leaf `base` is a Primrec-realization witness of `intrinsicWindow s ctx raw =
if packedWindow s ctx (intrinsicType raw) raw then intrinsicType raw + 1 else 0`, and for a node
with tag 0, 1 or 3 the intrinsic type is field 0. `typeFront tag arity base` leaves the leaf
unchanged except on keys with header `(tag, arity)`, where a positive report is replaced by the
successor of field 0 (numerically the same value). `atomTypeFront` does this for headers `(1,2)`
and `(3,1)`.

* `TypeFrontCalibrated` — the all-input calibration `IntrinsicWindowCalibrated` is preserved.
* `StoredTypeLeaf tag arity base` — leaf law: at a key with header `(tag, arity)` and field 0
  reported as `f`, a positive report `suc out` of the leaf has `out = f`.
* `OpenTypeFront` — the front has the law at its own header.
* `TypeFrontKeepsStoredType`, `LambdaClipKeepsStoredType`, `VariableFrontKeepsStoredType` — the
  law of an inner leaf passes through the three installed fronts (at any header).
* `VariableFrontStoredType` — the free-variable front has the law at header `(0,2)` outright.

Not claimed: passage through the memo to `windowGraph`; any re-installation; any row. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow variableResult)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)

/-- The window leaf with a positive report at header `(tag, arity)` replaced by the successor of
field 0. -/
def typeFront (tag arity : Nat) (base : Program 2) : Program 2 :=
  branch (onRaw (header tag arity)) base (branch base (constantZero 2) variableResult)

/-- The stored-type front for bound-variable and bottom nodes. -/
def atomTypeFront (base : Program 2) : Program 2 := typeFront 1 2 (typeFront 3 1 base)

/-- The fronts at headers `(1,2)` and `(3,1)` preserve the all-input calibration. -/
def TypeFrontCalibrated : Prop :=
  ∀ (s : Settings) (base : Program 2), IntrinsicWindowCalibrated s base →
    IntrinsicWindowCalibrated s (typeFront 1 2 base) ∧
    IntrinsicWindowCalibrated s (typeFront 3 1 base)

/-- A window leaf whose positive report at a key with header `(tag, arity)` is the successor of
the key's field 0. Arbitrary body, context and open terms. -/
def StoredTypeLeaf (tag arity : Nat) (base : Program 2) : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx k out f : OTerm α),
    Nonempty (Derivation body Γ (unary (header tag arity) (suc z) k)) →
    Nonempty (Derivation body Γ (unary (field 0) f k)) →
    Nonempty (Derivation body Γ (programGraph base (suc out) ![ctx, k])) →
    Nonempty (Derivation body Γ (eqn out f))

/-- The front has the law at its own header. -/
def OpenTypeFront : Prop :=
  ∀ (tag arity : Nat) (base : Program 2), StoredTypeLeaf tag arity (typeFront tag arity base)

/-- A type front keeps the law of its inner leaf. -/
def TypeFrontKeepsStoredType : Prop :=
  ∀ (tag arity tag' arity' : Nat) (base : Program 2),
    StoredTypeLeaf tag arity base → StoredTypeLeaf tag arity (typeFront tag' arity' base)

/-- The lambda clip keeps the law of its inner leaf. -/
def LambdaClipKeepsStoredType : Prop :=
  ∀ (tag arity : Nat) (base : Program 2),
    StoredTypeLeaf tag arity base → StoredTypeLeaf tag arity (lambdaClipWindow base)

/-- The free-variable front keeps the law of its inner leaf. -/
def VariableFrontKeepsStoredType : Prop :=
  ∀ (tag arity : Nat) (T : Program 1) (base : Program 2),
    StoredTypeLeaf tag arity base → StoredTypeLeaf tag arity (variableFrontWindow T base)

/-- The free-variable front has the law at the free-variable header. -/
def VariableFrontStoredType : Prop :=
  ∀ (T : Program 1) (base : Program 2), StoredTypeLeaf 0 2 (variableFrontWindow T base)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
