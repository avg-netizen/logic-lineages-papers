module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepDefinitions

/-! Frozen targets: source-head front tests on the two opaque parts of the installed raw checker
(`lem:arithmetic-accessibility`; map rows N4 `BoundStep` and B6 `LambdaStepInversion`; fields
`boundStep` of `SubstitutionRows` and `lambdaStep` of `LambdaInvariantRows`; Fable D2,
28 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableD2/SOURCE-FRONT-SOURCE-MAP.md`).

The installed raw program is `guardedRaw (strictDualRaw C s leaf (lambdaFallback other) …)` with
`leaf = withBetaLeaf Va U leaves`. Its root rule checkers `leaves tag` (tags 0–5, 7) and its
contextual checker `other` are existence witnesses carrying only the numeric calibrations
`LeafFit (fixed entries heads) leaves` and `ActualFallback other`. Every consumer of the joined
rules is parametric in `leaves` and `other`, so front tests on these two programs re-install by
restatement; a wrapper around the whole raw program would not (the consumers name
`guardedRaw (strictDualRaw …)`).

* `headTest k` — the head cell of the raw source (slot 0 of the tape `[source, payload, target]`)
  is `k`; `headTest 2` is the accepted `lambdaHeadTest`.
* `headFrontLeaf leaf` — rule tags 0–5 (mark, lower, select, copy, stat, fabs) reject a source
  whose head cell is 1 (bound variable) or 2 (lambda) before the leaf is called; rule tag 7
  (bottom) additionally checks that the target is a bottom node (header 3, one field); other tags
  are unchanged.
* `headOther other` — the contextual checker rejects a source whose head cell is 1.

Numeric statements (the calibration is preserved at every input):
`LowSourceRootParts`, `BottomPartTarget`, `BoundNoContext`, `HeadFrontLeafFit`,
`HeadOtherFallback`. Open-term laws on an arbitrary tape, body and context: `OpenHeadTest`,
`OpenHeadFrontLeafReject`, `OpenHeadFrontLeafBottom`, `OpenHeadOtherReject`.

Not claimed here: anything about the installed window (re-selection and the rows are separate
targets); the stored type of the bottom target; the content of any rule. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction branch constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open NumberedWindowAtomicRawStep (bottomRaw)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelope (nodeGood run)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open NumberedWindowInternalSparseRawTickTargets (ActualFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)

/-- The head cell of the raw source on the tape `[source, payload, target]` is `k`. -/
def headTest (k : Nat) : Program 3 :=
  onRaw (.composition equalityTest ![cellHead,literal 1 k]) 0

/-- The target on the tape is a bottom node: header 3 with one field. -/
def targetBottomShape : Program 3 := onRaw (nodeGood (literal 1 3) 1) 2

/-- The root rule checkers with bound-variable and lambda sources decided for rules 0–5 and the
shape of the target checked for the bottom rule. -/
def headFrontLeaf (leaf : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag < 6 then
    branch (headTest 1) (branch (headTest 2) (leaf tag) (constantZero 3)) (constantZero 3)
  else if tag = 7 then conjunction (leaf tag) targetBottomShape
  else leaf tag

/-- The contextual checker with bound-variable sources rejected before it is called. -/
def headOther (other : Program 3) : Program 3 := branch (headTest 1) other (constantZero 3)

/-- No root rule with tag below 6 applies to a source whose head cell is 1 or 2. -/
def LowSourceRootParts : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (q r tag : Nat) (fs : List Nat),
    (run cellHead q = 1 ∨ run cellHead q = 2) → tag < 6 →
    parts (fixed entries heads) q r tag fs = false

/-- The target of the bottom rule is a bottom node. -/
def BottomPartTarget : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (q r : Nat) (fs : List Nat),
    parts (fixed entries heads) q r 7 fs = true → ∃ t, r = bottomRaw t

/-- No context frame descends into a source whose head cell is 1. -/
def BoundNoContext : Prop :=
  ∀ q w r : Nat, run cellHead q = 1 → fallbackValue q w r = none

/-- The leaf front preserves the all-input calibration of the root rule checkers. -/
def HeadFrontLeafFit : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (leaf : Nat → Program 3),
    LeafFit (fixed entries heads) leaf → LeafFit (fixed entries heads) (headFrontLeaf leaf)

/-- The contextual front preserves the all-input calibration of the contextual checker. -/
def HeadOtherFallback : Prop :=
  ∀ other : Program 3, ActualFallback other → ActualFallback (headOther other)

/-- A head-cell report of the source gives the head test on any tape with that source. -/
def OpenHeadTest : Prop :=
  ∀ (k : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r : OTerm α),
    D B Γ (unary cellHead (numeral k) q) → D B Γ (bit (headTest k) ![q,w,r])

/-- On a source with head cell 1 or 2 the fronted checkers of rules 0–5 do not accept. -/
def OpenHeadFrontLeafReject : Prop :=
  ∀ (leaf : Nat → Program 3) (tag : Nat), tag < 6 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs : Fin 3 → OTerm α),
    (D B Γ (bit (headTest 1) xs) ∨ D B Γ (bit (headTest 2) xs)) →
    D B Γ (bit (headFrontLeaf leaf tag) xs) → D B Γ (⊥ : Formula α)

/-- An accepted fronted bottom rule exposes the original leaf and the bottom shape of its
target. -/
def OpenHeadFrontLeafBottom : Prop :=
  ∀ (leaf : Nat → Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α),
    D B Γ (bit (headFrontLeaf leaf 7) xs) →
    D B Γ (bit (leaf 7) xs) ∧ D B Γ (bit targetBottomShape xs)

/-- On a source with head cell 1 the fronted contextual checker returns no frame. -/
def OpenHeadOtherReject : Prop :=
  ∀ (other : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (n : OTerm α),
    D B Γ (bit (headTest 1) xs) →
    D B Γ (programGraph (headOther other) (suc n) xs) → D B Γ (⊥ : Formula α)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
