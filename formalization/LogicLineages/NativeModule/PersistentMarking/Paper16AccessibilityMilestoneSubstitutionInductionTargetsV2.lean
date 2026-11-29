module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

/-! Frozen targets: the structural induction under computable substitution (map row S1 of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`) as an internal
ID₁ statement on an installed window, relative to named arithmetic rows (Fable C,
27 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableC/S1-SOURCE-MAP.md`).

Printed (`ordinals.tex`, end of the proof of `lem:arithmetic-accessibility`): "Structural
induction under a computable substitution now makes every auxiliary term computable and hence
accessible."

Representation of the stack. The external template
(`PersistentMarking/NumberedWindowStructuralComputabilityTargets`) states the induction for a
list `values` of terms and an `Environment`: every bound position of the source context is sent
by `substitute values 0` to a computable term. The internal statement keeps exactly that shape.
A stack is a code `e`, used only through three program graphs:

* `instantiated P e q r` — `r` is the address obtained from the address `q` by the stack `e`
  (the internal `substitute values 0 q`, on least representatives);
* `pushed P σ u e s` — `s` is `e` with one more argument `u` recorded at the binder type `σ`
  (the internal `.cons u values` under `C.push σ`);
* the numeral `P.empty` — the empty stack.

`environment … e` is the object formula "for every listed type `σ`, every bound-variable address
typed `σ` is sent by `e` to an address computable at `σ`": a finite conjunction over the window's
types of universally quantified implications. It mentions the computability formulas, so it is
a formula of the language with the inductive predicate, not a program graph.

Induction measure. Instances are not smaller than their sources and a carrier is not known to
be accessible, so the induction is neither on the instance nor on `I`. It is natural induction
on a depth bound `n` for the *uninstantiated* address, with the stack universally quantified
inside the invariant: `depthAt P n q` is a program graph ("the address `q` has structural depth
below `n`"); nothing has depth `0`, every carrier has some positive depth, and a compound
address of depth `n + 1` has its children at depth `n` (rows `depthZero`, `depthTotal`, `shape`,
`instLambda`, `instHead`).

`SubstitutionRows` names the arithmetic. None of its fields is asserted here; the programs of
`StackPrograms` are parameters and no program is constructed. Not claimed: that programs
satisfying the rows exist on any window, `TypedCarrierComputability`, `AllTerms`,
`lem:arithmetic-accessibility`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.SourcePresentation (Data sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalProbeTargets (typedAt typeCode)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalLiteralJoinedBetaOutcomeProof (BetaOutcomeAt)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow TypedCarrierComputability)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2

/-- The programs through which a stack of arguments is used. They are parameters of every
statement below; none is constructed here. -/
structure StackPrograms where
  /-- `depthAt`: accepts `[n, q]` when the address `q` has structural depth below `n`. -/
  depth : Program 2
  /-- `instantiated`: accepts `[e, q, r]` when `r` is the instance of `q` by the stack `e`. -/
  inst : Program 3
  /-- `pushed`: accepts `[type code, u, e, s]` when `s` is `e` with `u` pushed at that type. -/
  push : Program 4
  /-- The code of the empty stack. -/
  empty : Nat
  /-- Recognizer of bound-variable addresses. -/
  bound : Program 1
  /-- Recognizer of constructor addresses (ordinary and numbered heads). -/
  head : Program 1
  /-- `argumentOf`: accepts `[x, a]` when `a` is the address of a base or extra argument of the
  constructor address `x`. -/
  argument : Program 2

/-- The address `q` has structural depth below `n`. -/
def depthAt (P : StackPrograms) {α : Type} (n q : OTerm α) : Formula α :=
  programGraph P.depth (suc z) ![n, q]

/-- `r` is the instance of the address `q` by the stack `e`. -/
def instantiated (P : StackPrograms) {α : Type} (e q r : OTerm α) : Formula α :=
  programGraph P.inst (suc z) ![e, q, r]

/-- `s` is the stack `e` with the argument `u` pushed at the binder type `σ`. -/
def pushed (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type}
    (u e s : OTerm α) : Formula α :=
  programGraph P.push (suc z) ![numeral (typeCode σ), u, e, s]

/-- `a` is the address of an argument of the constructor address `x`. -/
def argumentOf (P : StackPrograms) {α : Type} (x a : OTerm α) : Formula α :=
  programGraph P.argument (suc z) ![x, a]

/-- Finite conjunction; the empty conjunction is `⊥ → ⊥`. -/
def conjunctionOf {α : Type} : List (Formula α) → Formula α
  | [] => (⊥ : Formula α).imp ⊥
  | f :: fs => f ⊓ conjunctionOf fs

/-- Matrix of the environment formula at one type: bound variable `b` (index 0), image `w`
(index 1). -/
def environmentMatrix (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type}
    (e : OTerm α) : Formula (α ⊕ Fin 2) :=
  (carrier data false c (.var (.inr 0)) ⊓
    (atom P.bound (.var (.inr 0)) ⊓
      (typedAt h σ (.var (.inr 0)) ⊓
        instantiated P (e.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))))).imp
    (formula p σ (.var (.inr 1)))

/-- Every bound-variable address typed `σ` is sent by `e` to an address computable at `σ`. -/
def environmentAt (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type}
    (e : OTerm α) : Formula α :=
  allBlock (environmentMatrix data c p h P σ e)

/-- `e` is a stack of computable arguments: the environment condition at every listed type. -/
def environment (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) {α : Type} (e : OTerm α) :
    Formula α :=
  conjunctionOf (types.map fun σ => environmentAt data c p h P σ e)

/-- Matrix of the argument condition at one type: argument `a` (index 0). -/
def argumentsMatrix (p : Program 3) (h : Program 2) (P : StackPrograms)
    (σ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} (x : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  (argumentOf P (x.relabel Sum.inl) (.var (.inr 0)) ⊓ typedAt h σ (.var (.inr 0))).imp
    (formula p σ (.var (.inr 0)))

/-- Every argument of `x` typed `σ` is computable at `σ`. -/
def argumentsAt (p : Program 3) (h : Program 2) (P : StackPrograms)
    (σ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} (x : OTerm α) : Formula α :=
  allBlock (argumentsMatrix p h P σ x)

/-- All arguments of the constructor address `x` are computable at their types. -/
def argumentsComputable (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) {α : Type} (x : OTerm α) :
    Formula α :=
  conjunctionOf (types.map fun σ => argumentsAt p h P σ x)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Scalar carrier of the window. -/
abbrev carrierOn (A : InstalledWindow S K W) (c : Nat) {α : Type} (q : OTerm α) : Formula α :=
  carrier A.presentation false c q

/-- Typing at a window type. -/
abbrev typedOn (A : InstalledWindow S K W) (τ : Ty) {α : Type} (q : OTerm α) : Formula α :=
  typedAt (chosenH A.probes W) (formulaType τ) q

/-- Computability at a window type, with the window's application program. -/
abbrev computableOn (A : InstalledWindow S K W) (τ : Ty) {α : Type} (q : OTerm α) : Formula α :=
  formula (windowApp A) (formulaType τ) q

/-- The environment formula of the window. -/
abbrev environmentOn (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) {α : Type}
    (e : OTerm α) : Formula α :=
  environment A.presentation c (windowApp A) (chosenH A.probes W) P (K.map formulaType) e

/-- The argument condition of the window. -/
abbrev argumentsOn (A : InstalledWindow S K W) (P : StackPrograms) {α : Type} (x : OTerm α) :
    Formula α :=
  argumentsComputable (windowApp A) (chosenH A.probes W) P (K.map formulaType) x

/-- S1. For every stack of computable arguments, every typed carrier instantiated by the stack
is computable at its type. -/
def SubstitutionInduction (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (τ : Ty) (_ : τ ∈ K) (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A τ q) →
    D A.presentation c Γ (environmentOn A c P e) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (computableOn A τ r)

/-- The named arithmetic rows of S1. Map rows: `shape` = D1 with D2/D3 (by depth);
`instFree`, `instBottom`, `instApplication`, `instLambda`, `instHead`, `pushBound`, `instEmpty`,
`emptyBound` = the shape laws of substitution (S1 (a)/(b)); `boundNeutral`, `boundStep` = N4;
`constructorFact` = H3; `lambdaReducts` = the function-side half of B7. -/
structure SubstitutionRows (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (P : StackPrograms) : Prop where
  /-- The window's types contain both components of each listed arrow. -/
  arrowClosed : ∀ σ ρ : Ty, (.arrow σ ρ : Ty) ∈ K → σ ∈ K ∧ ρ ∈ K
  /-- Nothing has depth zero. -/
  depthZero : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D A.presentation c Γ (depthAt P z q) → D A.presentation c Γ ⊥
  /-- Every carrier has a positive depth. -/
  depthTotal : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c q) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (depthAt P (suc n) (q.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- D1 (with D2, D3 for applications). A typed carrier of depth `n + 1` is a free variable,
  a bottom, a bound variable, a constructor, a lambda (only at an arrow type), or an accepted
  application of typed carriers of depth `n`. -/
  shape : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (n q : OTerm α)
      (goal : Formula α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A τ q) →
    D A.presentation c (atom freeSource q :: Γ) goal →
    D A.presentation c (atom bottomSource q :: Γ) goal →
    D A.presentation c (atom P.bound q :: Γ) goal →
    D A.presentation c (atom P.head q :: Γ) goal →
    (∀ σ ρ : Ty, τ = .arrow σ ρ →
      D A.presentation c ((atom neutralSource q).not :: Γ) goal) →
    (∀ σ : Ty, (.arrow σ τ : Ty) ∈ K →
      ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (x u : OTerm β),
        (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
        D A.presentation c Δ (depthAt P (n.relabel j) x) →
        D A.presentation c Δ (carrierOn A c x) →
        D A.presentation c Δ (typedOn A (.arrow σ τ) x) →
        D A.presentation c Δ (depthAt P (n.relabel j) u) →
        D A.presentation c Δ (carrierOn A c u) →
        D A.presentation c Δ (typedOn A σ u) →
        D A.presentation c Δ (accepts (windowApp A) x u (q.relabel j)) →
        D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The instance of a free variable is a free-variable carrier. -/
  instFree : ∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (atom freeSource q) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom freeSource r)
  /-- The instance of a bottom is a bottom carrier. -/
  instBottom : ∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (atom bottomSource q) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom bottomSource r)
  /-- Substitution commutes with application: the instance of an accepted application is the
  accepted application of the instances. -/
  instApplication : ∀ (σ τ : Ty), (.arrow σ τ : Ty) ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (e x u q r : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A (.arrow σ τ) x) →
    D A.presentation c Γ (carrierOn A c u) →
    D A.presentation c Γ (typedOn A σ u) →
    D A.presentation c Γ (accepts (windowApp A) x u q) →
    D A.presentation c Γ (instantiated P e q r) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rx ru : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (instantiated P (e.relabel j) (x.relabel j) rx) →
      D A.presentation c Δ (instantiated P (e.relabel j) (u.relabel j) ru) →
      D A.presentation c Δ (accepts (windowApp A) rx ru (r.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- Substitution under a binder. The instance `r` of a lambda address `q` of depth `n + 1` is
  again a typed non-neutral carrier, and every aligned beta outcome `y` of `r` at an argument
  `u` is the instance, by the stack with `u` pushed, of a typed carrier `b` of depth `n` (the
  body of `q` in the pushed context). -/
  instLambda : ∀ (σ ρ : Ty), (.arrow σ ρ : Ty) ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (n e q r : OTerm α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A (.arrow σ ρ) q) →
    D A.presentation c Γ (atom neutralSource q).not →
    D A.presentation c Γ (instantiated P e q r) →
    (D A.presentation c Γ (carrierOn A c r) ∧
      D A.presentation c Γ (typedOn A (.arrow σ ρ) r) ∧
      D A.presentation c Γ (atom neutralSource r).not) ∧
    ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (u y ctx result dom cod fn arg sc st after q' r' d e' f a bind body : OTerm β)
      (goal : Formula β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (unary A.scalar (suc z) (r.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) u) →
      D A.presentation c Δ
        (parsedApplicationInputs (r.relabel j) u ctx result dom cod fn arg) →
      AlignedBetaRow L₀ A.least U (sourceBody A.presentation c) Δ
        ctx dom cod fn arg sc st after q' r' d e' f a bind body y →
      (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (b s : OTerm γ),
        (∀ φ ∈ Δ, φ.relabel k ∈ Ω) →
        D A.presentation c Ω (depthAt P ((n.relabel j).relabel k) b) →
        D A.presentation c Ω (carrierOn A c b) →
        D A.presentation c Ω (typedOn A ρ b) →
        D A.presentation c Ω
          (pushed P (formulaType σ) (u.relabel k) ((e.relabel j).relabel k) s) →
        D A.presentation c Ω (instantiated P s b (y.relabel k)) →
        D A.presentation c Ω (goal.relabel k)) →
      D A.presentation c Δ goal
  /-- The pushed stack on bound variables: the newest position goes to the pushed argument
  (only at the pushed type), every other position to what the old stack gives some bound
  variable of the same type. -/
  pushBound : ∀ (σ ρ : Ty), σ ∈ K → ρ ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (u e s b w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (pushed P (formulaType σ) u e s) →
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (typedOn A ρ b) →
    D A.presentation c Γ (instantiated P s b w) →
    (ρ = σ → D A.presentation c (eqn w u :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (b' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (carrierOn A c b') →
      D A.presentation c Δ (atom P.bound b') →
      D A.presentation c Δ (typedOn A ρ b') →
      D A.presentation c Δ (instantiated P (e.relabel j) b' (w.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The empty stack is the identity on carriers. -/
  instEmpty : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (instantiated P (numeral P.empty) q q)
  /-- The empty stack sends bound variables to bound-variable carriers. -/
  emptyBound : ∀ (α : Type) (Γ : List (Formula α)) (b w : OTerm α),
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (instantiated P (numeral P.empty) b w) →
    D A.presentation c Γ (carrierOn A c w) ∧ D A.presentation c Γ (atom P.bound w)
  /-- N4, first half: a bound variable passes the neutral test. -/
  boundNeutral : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (atom P.bound x) → D A.presentation c Γ (atom neutralSource x)
  /-- N4, second half (`BoundStep`): the only direct reduct of a bound variable is a bottom. -/
  boundStep : ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (atom P.bound x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom bottomSource y)
  /-- Substitution on a constructor: the instance is a typed constructor carrier, and each of
  its typed arguments is the instance of a typed carrier of depth `n` (an argument of the
  source). -/
  instHead : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (n e q r : OTerm α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A τ q) →
    D A.presentation c Γ (atom P.head q) →
    D A.presentation c Γ (instantiated P e q r) →
    (D A.presentation c Γ (carrierOn A c r) ∧
      D A.presentation c Γ (typedOn A τ r) ∧
      D A.presentation c Γ (atom P.head r)) ∧
    ∀ (σ : Ty), σ ∈ K → ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a : OTerm β)
      (goal : Formula β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (argumentOf P (r.relabel j) a) →
      D A.presentation c Δ (typedOn A σ a) →
      (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (b : OTerm γ),
        (∀ φ ∈ Δ, φ.relabel k ∈ Ω) →
        D A.presentation c Ω (depthAt P ((n.relabel j).relabel k) b) →
        D A.presentation c Ω (carrierOn A c b) →
        D A.presentation c Ω (typedOn A σ b) →
        D A.presentation c Ω
          (instantiated P ((e.relabel j).relabel k) b (a.relabel k)) →
        D A.presentation c Ω (goal.relabel k)) →
      D A.presentation c Δ goal
  /-- H3 (L): a typed constructor carrier with computable arguments is computable. -/
  constructorFact : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (computableOn A τ x)
  /-- B7, function-side half (the frozen open row of `…TypedRowsTargetsV2`). -/
  lambdaReducts : LambdaReducts A L₀ U c

/-- Subject reduction for one raw hop (used only to recover `NeutralReducts`). -/
def DirectPreservesType (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (typedOn A τ y)

/-- N4 as a consequence of its two rows: bound variables are computable at every type. -/
def BoundVariablesComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P →
    ∀ (τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type) (Γ : List (Formula α))
      (x : OTerm α),
      D A.presentation c Γ (carrierOn A c x) →
      D A.presentation c Γ (atom P.bound x) →
      D A.presentation c Γ (formula (windowApp A) τ x)

/-- S1 from its rows. -/
def SubstitutionInductionFromRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → SubstitutionInduction A c P

/-- `TypedCarrierComputability` is S1 at the empty stack. -/
def TypedComputabilityFromSubstitution : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    A.probes.applicationGuard =
      NumberedWindowInternalSparseApplicationFrontend.applicationGuard A.scalar A.least →
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → TypedCarrierComputability A c

/-- The row `NeutralReducts` of `…TypedRowsTargetsV2` from the rows of S1 and subject
reduction. -/
def NeutralReductsFromSubstitution : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → DirectPreservesType A c →
    NeutralReducts A c

/-- The aligned beta outcome of a typed non-neutral carrier is a typed carrier at the codomain
(map row B3, in the continuation format of `BetaOutcomeAt`). Named, not asserted. -/
def BetaTargetTyped (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat) :
    Prop :=
  ∀ (σ τ : Ty), (.arrow σ τ : Ty) ∈ K → ∀ (α : Type) (Γ : List (Formula α))
    (x u t y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c t y) →
    BetaOutcomeAt (sourceBody A.presentation c) Γ A.scalar L₀ A.least U x u y
      (carrierOn A c y ⊓ typedOn A τ y)

/-- The row `LambdaInstances` of `…TypedRowsTargetsV2` from the rows of S1 and `BetaTargetTyped`:
once every typed carrier is computable, so is every aligned beta outcome. -/
def LambdaInstancesFromSubstitution : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → BetaTargetTyped A L₀ U c →
    LambdaInstances A L₀ U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
