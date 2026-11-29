module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFiveRootsTargetsV1

/-! Frozen targets (Fable G, 28 November 2026; source map
`verification/local-fable-continuation-2026-11-28/fableG/RAW-CASES-SOURCE-MAP.md`): the field
`constructorStep` of `OpenRows` (`Paper16AccessibilityMilestoneOpenRowsTargetsV2`), reduced to the
cases of one raw step out of a typed constructor address.

Printed (`ordinals.tex`, proof of `lem:arithmetic-accessibility`): "The neutral lemma reduces this
assertion to its direct reducts. Ordinary marking … the added lowering rule … Select … Copy … the
multiset rule … Abstraction creation … A base or extra argument reduction … Bottom is computable.
These exhaust the rules."

* `TypedDirectEdgeOpen` — closed statement, every installed window: a direct edge out of a typed
  address opens to one raw tape `![ctx,ty,q,w,r]` with both addresses in literal form, the type code
  of the tape, both guards, the raw acceptance, both least reports, and the target a carrier typed at
  the same type (`EdgeReports`).
* `RawDispatch`, `AbstractionRootCase`, `BottomRootCase`, `ContextualCase` — the NAMED OPEN PREMISES:
  rule exhaustion on the raw tape, and the three cases not covered by the checked five-root consumer.
  None is asserted here.
* `FiveRootsCase` — the Mark/Lower/Select/Copy/Stat cases; `FiveRootsCaseOnInstalledRaw` states that
  the checked `FiveConstructorRootReducts` supplies it under `ConstructorInstallation`.
* `ConstructorReductCasesFromRawCases`, `ConstructorStepOnInstalledRaw` — the assembly: the field (as
  `ConstructorRuleRowsNeutralTargetsV1.ConstructorStep`, which is the field's body word for word) from
  the installation equations and exactly the four open premises.

Not claimed: any of the four open premises; that a window with `ConstructorInstallation` exists;
`constructorStep` on any window. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1 (ConstructorReductCases ConstructorStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowHop)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The reports of one opened direct edge between the addresses `addressTerm ctx ty src` and
`addressTerm ctx ty dst`, typed at `τ`, on the raw tape `![ctx,ty,q,w,r]`. -/
structure EdgeReports (A : InstalledWindow S K W) (c : Nat) (τ : Ty) {α : Type}
    (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α) : Prop where
  typeCode : D A.presentation c Γ (eqn ty (numeral (encodeTy τ)))
  contextValid : D A.presentation c Γ (programGraph A.contextGuard (suc z) ![ctx])
  typeValid : D A.presentation c Γ (programGraph A.typeGuard (suc z) ![ty])
  raw : D A.presentation c Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r])
  before : D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q])
  after : D A.presentation c Γ (programGraph A.least (suc dst) ![ctx,ty,r])
  targetCarrier : D A.presentation c Γ (carrierOn A c (addressTerm ctx ty dst))
  targetType : D A.presentation c Γ (typedOn A τ (addressTerm ctx ty dst))

/-- The hypotheses of the field `constructorStep` at the address `x`. -/
structure SourceFacts (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (τ : Ty) {α : Type} (Γ : List (Formula α)) (x : OTerm α) : Prop where
  carried : D A.presentation c Γ (carrierOn A c x)
  typed : D A.presentation c Γ (typedOn A τ x)
  head : D A.presentation c Γ (atom P.head x)
  arguments : D A.presentation c Γ (argumentsOn A P x)
  smaller : D A.presentation c Γ (smallerOn A c P Q x)

/-- Closed statement. A direct edge out of an address typed at `τ` opens to its raw tape; the target
is typed at `τ` too (both addresses store the tape's type code). -/
def TypedDirectEdgeOpen : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat),
    CarrierTypingCases A c →
    ∀ (τ : Ty) (α : Type) (Γ : List (Formula α)) (x y : OTerm α) (goal : Formula α),
    D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty q w r src dst : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (eqn (x.relabel j) (addressTerm ctx ty src)) →
      D A.presentation c Δ (eqn (y.relabel j) (addressTerm ctx ty dst)) →
      EdgeReports A c τ Δ ctx ty q w r src dst →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

/-- The input of the checked five-root consumer: a Mark (0,1), Lower (1,0), Select (2,3) or Copy
(3,0) root report, or the Stat (4,1) root triple with its payload. -/
def FiveRootReport (A : InstalledWindow S K W) (c : Nat) {α : Type} (Γ : List (Formula α))
    (ctx ty q w r : OTerm α) : Prop :=
  (D A.presentation c Γ (programGraph (rawRootAt 0 1) (suc z) ![ctx,ty,q,w,r]) ∨
    D A.presentation c Γ (programGraph (rawRootAt 1 0) (suc z) ![ctx,ty,q,w,r]) ∨
    D A.presentation c Γ (programGraph (rawRootAt 2 3) (suc z) ![ctx,ty,q,w,r]) ∨
    D A.presentation c Γ (programGraph (rawRootAt 3 0) (suc z) ![ctx,ty,q,w,r])) ∨
  (∃ payload, D A.presentation c Γ (programGraph rootTest (suc z) ![q,w,r]) ∧
    D A.presentation c Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) ∧
    D A.presentation c Γ (programGraph (guard 4 1) (suc z) ![q,payload,r]))

/-- Mark, Lower, Select, Copy and Stat at the root: the reduct is computable. -/
def FiveRootsCase (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
    EdgeReports A c τ Γ ctx ty q w r src dst →
    SourceFacts A c P Q τ Γ (addressTerm ctx ty src) →
    FiveRootReport A c Γ ctx ty q w r →
    D A.presentation c Γ (computableOn A τ (addressTerm ctx ty dst))

/-- OPEN PREMISE. Abstraction creation (root rule 5): the reduct is computable. -/
def AbstractionRootCase (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
    EdgeReports A c τ Γ ctx ty q w r src dst →
    SourceFacts A c P Q τ Γ (addressTerm ctx ty src) →
    D A.presentation c Γ (programGraph (rawRootAt 5 0) (suc z) ![ctx,ty,q,w,r]) →
    D A.presentation c Γ (computableOn A τ (addressTerm ctx ty dst))

/-- OPEN PREMISE. The root rule with a bottom-shaped raw target: the reduct is a bottom address. -/
def BottomRootCase (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
    EdgeReports A c τ Γ ctx ty q w r src dst →
    SourceFacts A c P Q τ Γ (addressTerm ctx ty src) →
    D A.presentation c Γ (programGraph rootTest (suc z) ![q,w,r]) →
    D A.presentation c Γ (programGraph (nodeGood (literal 1 3) 1) (suc z) ![r]) →
    D A.presentation c Γ (atom bottomSource (addressTerm ctx ty dst))

/-- OPEN PREMISE. Context closure (a raw step whose witness is not a root witness: a base or extra
argument reduction): the reduct is computable. -/
def ContextualCase (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
    EdgeReports A c τ Γ ctx ty q w r src dst →
    SourceFacts A c P Q τ Γ (addressTerm ctx ty src) →
    D A.presentation c Γ (programGraph rootTest z ![q,w,r]) →
    D A.presentation c Γ (computableOn A τ (addressTerm ctx ty dst))

/-- OPEN PREMISE. Rule exhaustion on the raw tape of a step out of a typed constructor address:
one of the five checked roots, abstraction creation, the bottom root, or a non-root witness. -/
def RawDispatch (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α)
    (goal : Formula α),
    EdgeReports A c τ Γ ctx ty q w r src dst →
    SourceFacts A c P Q τ Γ (addressTerm ctx ty src) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      FiveRootReport A c Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (programGraph (rawRootAt 5 0) (suc z)
        ![ctx.relabel j,ty.relabel j,q.relabel j,w.relabel j,r.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (programGraph rootTest (suc z) ![q.relabel j,w.relabel j,r.relabel j]) →
      D A.presentation c Δ (programGraph (nodeGood (literal 1 3) 1) (suc z) ![r.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (programGraph rootTest z ![q.relabel j,w.relabel j,r.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

/-- Every direct reduct of a typed constructor carrier with computable arguments is a bottom or
computable, from rule exhaustion and the four cases. -/
def ConstructorReductCasesFromRawCases : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms),
    CarrierTypingCases A c → RawDispatch A c P Q → FiveRootsCase A c P Q →
    AbstractionRootCase A c P Q → BottomRootCase A c P Q → ContextualCase A c P Q →
    ConstructorReductCases A c P Q

/-- The raw program of the five-root installation over an arbitrary earlier raw program: the Stat
wrapper, with its child path restricted to the four-root program, around the Mark/Lower/Select/Copy
wrappers. -/
def fiveRootRaw (A : InstalledWindow S K W) (C W₀ : Program 3) (Q : ConstructorPrograms)
    (oldRaw : Program 5) : Program 5 :=
  statRaw A.contextGuard A.typeGuard
    (compiledStat S K C A.scalar W₀ A.least
      (statChildPath A.scalar A.contextGuard A.typeGuard
        (fourHeadRaw A.contextGuard A.typeGuard A.scalar A.least (guardedChildLeast W₀ A.least) K
          (chosenH A.probes W) Q oldRaw) A.least) permutation Q)
    (fourHeadRaw A.contextGuard A.typeGuard A.scalar A.least (guardedChildLeast W₀ A.least) K
      (chosenH A.probes W) Q oldRaw)

/-- The program equations a constructor row assumes of the common tuple: exactly the equations of
the checked `FiveConstructorRootReducts`. The guards read `Q.rank`/`Q.base`/`Q.extras` only;
`Q.below` is the comparison over the final `A.path`. -/
structure ConstructorInstallation (A : InstalledWindow S K W) (P : StackPrograms)
    (Q : ConstructorPrograms) (C W₀ : Program 3) (oldRaw : Program 5) (extrasFuel : Program 2) :
    Prop where
  head : P.head = constructorHead
  argument : P.argument = constructorArgument A.scalar (guardedChildLeast W₀ A.least) (K.map encodeTy)
  base : Q.base = coordinateBag A.scalar (guardedChildLeast W₀ A.least) (K.map encodeTy) false
  extras : Q.extras = coordinateBag A.scalar (guardedChildLeast W₀ A.least) (K.map encodeTy) true
  below : Q.below = compareConstructors (dCore A.scalar A.path permutation) Q
    (statPairFuel C (fixed S K) K) extrasFuel
  raw : A.raw = fiveRootRaw A C W₀ Q oldRaw

/-- The five root cases hold on every window with the installation equations. -/
def FiveRootsCaseOnInstalledRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms) (C W₀ : Program 3) (oldRaw : Program 5)
    (extrasFuel : Program 2),
    DecisionSourceUniverse.Closed K → CarrierTypingCases A c → CarrierDownward A c →
    ConstructorInstallation A P Q C W₀ oldRaw extrasFuel → FiveRootsCase A c P Q

/-- The field `constructorStep` on a window with the installation equations, from exactly the four
open premises. -/
def ConstructorStepOnInstalledRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (win : Program 3) (P : StackPrograms)
    (Q : ConstructorPrograms) (C W₀ : Program 3) (oldRaw : Program 5) (extrasFuel : Program 2),
    JoinedAt A L₀ U c → CarrierShapeCases A c win → DecisionSourceUniverse.Closed K →
    CarrierTypingCases A c → CarrierDownward A c →
    ConstructorInstallation A P Q C W₀ oldRaw extrasFuel →
    RawDispatch A c P Q → AbstractionRootCase A c P Q → BottomRootCase A c P Q →
    ContextualCase A c P Q → ConstructorStep A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
