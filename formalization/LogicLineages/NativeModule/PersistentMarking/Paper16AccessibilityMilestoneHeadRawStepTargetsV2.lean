module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaTypedRawCasesProof

/-! Frozen targets: the raw step law at a bound-variable source and the class of a raw step at a
lambda source, on the installed raw checker with the source-head fronts of
`Paper16AccessibilityMilestoneSourceFrontTargetsV2` on its two opaque parts
(`lem:arithmetic-accessibility`; map rows N4 and B6; Fable D2, 28 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableD2/SOURCE-FRONT-SOURCE-MAP.md`).

`selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback other)` is the raw slot of every window
of this round (`guardedRaw (strictDualRaw …)`), for arbitrary leaf programs. Here
`leaf = withBetaLeaf Vb U (headFrontLeaf leaves)` and `other = headOther other₀`; `leaves` and
`other₀` stay arbitrary (no calibration is assumed: these are laws of the visible code).

* `OpenLowRootBottom` — a successful root call at a source whose head cell is 1 or 2 has a
  bottom-shaped target (rules 0–5 are rejected by the leaf front, the beta rule by its own
  auxiliary-source test, the bottom rule exposes the target's shape).
* `OpenBoundRawStep` — an accepted raw step from a source with head cell 1 has a bottom-shaped
  target; both endpoint windows are returned.
* `OpenLambdaRawStepClass` — an accepted raw step from a source with head cell 2 has a
  bottom-shaped target or a target with head cell 2; both endpoint windows are returned.

Not claimed: the type stored in the bottom target; the body step under the binder (the
coordinator's `exact_OpenLambdaTypedRawCases` gives it); anything at address level. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawTick (rootCall)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)

/-- A successful root call at a bound-variable or lambda source has a bottom-shaped target. -/
def OpenLowRootBottom : Prop :=
  ∀ (Vb : Program 1) (U : Program 2) (leaves : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r : OTerm α),
    let P := atomicRoot (root (leafAtAuxiliary (withBetaLeaf Vb U (headFrontLeaf leaves))))
    (D B Γ (unary cellHead (numeral 1) q) ∨ D B Γ (unary cellHead (numeral 2) q)) →
    D B Γ (bit (rootCall P) ![q,w,r]) →
    D B Γ (unary (nodeGood (literal 1 3) 1) (suc z) r)

/-- An accepted raw step from a source with head cell 1 goes to a bottom-shaped target. -/
def OpenBoundRawStep : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let raw := selectedJoinedRaw s base T V TV baseM (withBetaLeaf Vb U (headFrontLeaf leaves))
      (lambdaFallback (headOther other))
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    D B Γ (unary cellHead (numeral 1) q) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (unary (nodeGood (literal 1 3) 1) (suc z) r) ∧
      D B Γ (windowAt Q ctx ty q) ∧ D B Γ (windowAt Q ctx ty r)

/-- An accepted raw step from a source with head cell 2 goes to a bottom-shaped target or to a
target with head cell 2. -/
def OpenLambdaRawStepClass : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let raw := selectedJoinedRaw s base T V TV baseM (withBetaLeaf Vb U (headFrontLeaf leaves))
      (lambdaFallback (headOther other))
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    D B Γ (unary cellHead (numeral 2) q) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (unary (nodeGood (literal 1 3) 1) (suc z) r ⊔ unary cellHead (numeral 2) r) ∧
      D B Γ (windowAt Q ctx ty q) ∧ D B Γ (windowAt Q ctx ty r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepTargetsV2
