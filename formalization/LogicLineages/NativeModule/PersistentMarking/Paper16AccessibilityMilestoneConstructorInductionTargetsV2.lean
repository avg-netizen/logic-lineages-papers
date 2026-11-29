module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

/-! Frozen targets: the lexicographic induction (L) of the constructor case (map rows H2/H3 of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`) as an internal
derivation from named rows (Fable C, 28 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableC/H2-SOURCE-MAP.md`).

Printed (`ordinals.tex`, proof of `lem:arithmetic-accessibility`): "Finally prove that a
constructor with computable arguments is computable by the lexicographic induction
(head class, base multiset, label in ℕ ∪ {ω}, extra multiset). Use finite induction on head
classes, J-induction on the base list, ordinary induction on finite labels followed by the ω
case, and J-induction on extras. Every earlier invariant quantifies all later parameters,
including the output type and the finite typed extra list."

Internal form. The four coordinates of a constructor address `x` are read by program graphs
(`ConstructorPrograms`, parameters, none constructed):

* `rankIs Q r x` — the head class of `x` has rank `r` (a numeral below a meta-level bound `N`;
  the finite induction on head classes is a meta-level strong induction on `r`);
* `baseOf Q x m`, `extrasOf Q x m` — `m` is the code of the base / extra argument multiset
  (the two J-inductions are slice inductions on `membership true m`);
* `labelBelow Q n x` — the label of `x` is finite and below `n` (natural induction on the
  bound); `atom Q.omega x` — the label is ω;
* `lexBelow Q x' x` — `x'` is below `x` in the lexicographic order (L).

`smaller … x` is the object formula "every constructor carrier with computable arguments that
is below `x` is computable at each of its types" — the induction hypothesis of (L) as one
formula. The row `step` is the constructor step relative to it (it contains map row H1 and the
per-rule arguments: neutral lemma, downward closure, the lambda fact for abstraction creation,
arrow elimination for select). `belowFinite` / `belowOmega` analyse `lexBelow` into the four
coordinates; the remaining rows are totality of the coordinates and J of the two multisets.

`ConstructorFactFromRows` is the skeleton: the four nested inductions. Not claimed: any field
of `ConstructorRows`, that programs with these rows exist, `ConstructorFact`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (Data)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

/-- The programs that read the coordinates of the order (L). Parameters; none is constructed. -/
structure ConstructorPrograms where
  /-- Output: the rank of the head class. -/
  rank : Program 1
  /-- Output: the code of the base argument multiset. -/
  base : Program 1
  /-- Output: the code of the extra argument multiset. -/
  extras : Program 1
  /-- Accepts `[n, x]` when the label of `x` is finite and below `n`. -/
  label : Program 2
  /-- Recognizer of the label ω. -/
  omega : Program 1
  /-- Accepts `[x', x]` when `x'` is below `x` in the lexicographic order (L). -/
  below : Program 2

def rankIs (Q : ConstructorPrograms) (r : Nat) {α : Type} (x : OTerm α) : Formula α :=
  programGraph Q.rank (numeral r) ![x]

def baseOf (Q : ConstructorPrograms) {α : Type} (x m : OTerm α) : Formula α :=
  programGraph Q.base m ![x]

def extrasOf (Q : ConstructorPrograms) {α : Type} (x m : OTerm α) : Formula α :=
  programGraph Q.extras m ![x]

def labelBelow (Q : ConstructorPrograms) {α : Type} (n x : OTerm α) : Formula α :=
  programGraph Q.label (suc z) ![n, x]

def lexBelow (Q : ConstructorPrograms) {α : Type} (x' x : OTerm α) : Formula α :=
  programGraph Q.below (suc z) ![x', x]

/-- `x` is computable at each listed type at which it is typed. -/
def typedComputable (p : Program 3) (h : Program 2)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) {α : Type} (x : OTerm α) :
    Formula α :=
  conjunctionOf (types.map fun τ => (typedAt h τ x).imp (formula p τ x))

/-- Matrix of a layer of the induction: constructor carrier `v` (index 0) with computable
arguments and a further condition `rest` on `v`. -/
def layerMatrix (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) {α : Type}
    (rest : Formula (α ⊕ Fin 1)) : Formula (α ⊕ Fin 1) :=
  (carrier data false c (.var (.inr 0)) ⊓
    (atom P.head (.var (.inr 0)) ⊓
      (argumentsComputable p h P types (.var (.inr 0)) ⊓ rest))).imp
    (typedComputable p h types (.var (.inr 0)))

/-- Every constructor carrier with computable arguments satisfying `rest` is computable at
each of its types. -/
def layer (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) {α : Type}
    (rest : Formula (α ⊕ Fin 1)) : Formula α :=
  allBlock (layerMatrix data c p h P types rest)

/-- The induction hypothesis of (L) at `x`: every constructor carrier with computable arguments
below `x` is computable at each of its types. -/
def smaller (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (Q : ConstructorPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    {α : Type} (x : OTerm α) : Formula α :=
  layer data c p h P types (lexBelow Q (.var (.inr 0)) (x.relabel Sum.inl))

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The window's `smaller`. -/
abbrev smallerOn (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) {α : Type} (x : OTerm α) : Formula α :=
  smaller A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) x

/-- The named rows of the constructor induction. `N` bounds the ranks of head classes. -/
structure ConstructorRows (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) : Prop where
  /-- Every constructor carrier has a head rank below `N`. -/
  rankTotal : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    (∀ r : Nat, r < N → D A.presentation c (rankIs Q r x :: Γ) goal) →
    D A.presentation c Γ goal
  /-- Every constructor carrier has a base multiset code. -/
  baseTotal : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (baseOf Q (x.relabel j) m) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- Every constructor carrier has an extra multiset code. -/
  extrasTotal : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (extrasOf Q (x.relabel j) m) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The label of a constructor carrier is ω or finite. -/
  labelCases : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c (atom Q.omega x :: Γ) goal →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (labelBelow Q (suc n) (x.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- No label is below zero. -/
  labelZero : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (labelBelow Q z x) → D A.presentation c Γ ⊥
  /-- J of the base multiset of a constructor with computable arguments (J1 with N6). -/
  baseAccessible : ∀ (α : Type) (Γ : List (Formula α)) (x m : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (baseOf Q x m) →
    D A.presentation c Γ (membership true m)
  /-- J of the extra multiset of a constructor with computable arguments (J1 with N6). -/
  extrasAccessible : ∀ (α : Type) (Γ : List (Formula α)) (x m : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (extrasOf Q x m) →
    D A.presentation c Γ (membership true m)
  /-- The order (L) below a constructor with a finite label: smaller head rank; or the same
  rank and a multiset-smaller base; or the same rank and base and a smaller label; or the same
  rank and base, a label not larger, and a multiset-smaller extra list. -/
  belowFinite : ∀ (r : Nat), r < N → ∀ (α : Type) (Γ : List (Formula α))
      (x x' mb n me : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (rankIs Q r x) → D A.presentation c Γ (baseOf Q x mb) →
    D A.presentation c Γ (labelBelow Q (suc n) x) → D A.presentation c Γ (extrasOf Q x me) →
    D A.presentation c Γ (carrierOn A c x') → D A.presentation c Γ (atom P.head x') →
    D A.presentation c Γ (lexBelow Q x' x) →
    (∀ r' : Nat, r' < r → D A.presentation c (rankIs Q r' x' :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mb' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) mb') →
      D A.presentation c Δ (edge A.presentation true c (mb.relabel j) mb') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c ((rankIs Q r x' ⊓ (baseOf Q x' mb ⊓ labelBelow Q n x')) :: Γ) goal →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (me' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) (mb.relabel j)) →
      D A.presentation c Δ (labelBelow Q (suc (n.relabel j)) (x'.relabel j)) →
      D A.presentation c Δ (extrasOf Q (x'.relabel j) me') →
      D A.presentation c Δ (edge A.presentation true c (me.relabel j) me') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The order (L) below a constructor with label ω: as `belowFinite`, with every finite label
  smaller than ω. -/
  belowOmega : ∀ (r : Nat), r < N → ∀ (α : Type) (Γ : List (Formula α))
      (x x' mb me : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (rankIs Q r x) → D A.presentation c Γ (baseOf Q x mb) →
    D A.presentation c Γ (atom Q.omega x) → D A.presentation c Γ (extrasOf Q x me) →
    D A.presentation c Γ (carrierOn A c x') → D A.presentation c Γ (atom P.head x') →
    D A.presentation c Γ (lexBelow Q x' x) →
    (∀ r' : Nat, r' < r → D A.presentation c (rankIs Q r' x' :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mb' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) mb') →
      D A.presentation c Δ (edge A.presentation true c (mb.relabel j) mb') →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) (mb.relabel j)) →
      D A.presentation c Δ (labelBelow Q n' (x'.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (me' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) (mb.relabel j)) →
      D A.presentation c Δ (atom Q.omega (x'.relabel j)) →
      D A.presentation c Δ (extrasOf Q (x'.relabel j) me') →
      D A.presentation c Δ (edge A.presentation true c (me.relabel j) me') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The constructor step (map row H1 with the per-rule arguments): a typed constructor
  carrier with computable arguments is computable if every constructor carrier with computable
  arguments below it is. -/
  step : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) → D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (computableOn A τ x)

/-- H3 (L): a typed constructor carrier with computable arguments is computable. This is the
field `constructorFact` of `SubstitutionRows`. -/
def ConstructorFact (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (computableOn A τ x)

/-- The lexicographic induction (L): H3 from the rows. -/
def ConstructorFactFromRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms) (N : Nat),
    ConstructorRows A c P Q N → ConstructorFact A c P

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionTargetsV2
