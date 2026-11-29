module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions
public import LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalizationDefinitions

/-! The comparison program for the constructor lexicographic order (L). The
multiset branches use the exact installed direct checker at a certificate
selected by bounded primitive recursion. The soundness fields below are
uniform in the two fuel programs. Sufficient fuel for actual rule steps is a
separate comparison-introduction obligation. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- Inputs [target constructor, source constructor]. -/
def atEndpoint (p : Program 1) (i : Fin 2) : Program 2 :=
  .composition p (fun _ : Fin 1 => .projection i)

def compareValues (cmp : Program 2) (p : Program 1) : Program 2 :=
  .composition cmp ![atEndpoint p 0, atEndpoint p 1]

/-- Disjunction of exact-one acceptance bits. -/
def either (p q : Program 2) : Program 2 :=
  branch (normalize p) (normalize q) (constantOne 2)

def rankEarlier (Q : ConstructorPrograms) : Program 2 := compareValues ltTest Q.rank

def rankSame (Q : ConstructorPrograms) : Program 2 := compareValues equalityTest Q.rank

def baseSame (Q : ConstructorPrograms) : Program 2 := compareValues equalityTest Q.base

def labelEarlier : Program 2 :=
  conjunction (atEndpoint numberedHeader 0)
    (either (atEndpoint ordinaryHeader 1)
      (conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)))

def labelSame : Program 2 :=
  either (conjunction (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1))
    (conjunction (atEndpoint numberedHeader 0)
      (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)))

/-- The PR recursion has inputs [fuel, source multiset, target multiset].
The step's tape is [candidate, previous optional witness, source, target].
An accepted candidate is stored with its successor tag. -/
def scanWitness (direct : Program 3) : Program 3 :=
  .recursion (constantZero 2)
    (branch (normalize (.composition direct ![.projection 2, .projection 0, .projection 3]))
      (.projection 1) (.composition .succ (fun _ : Fin 1 => .projection 0)))

def chosenWitness (direct : Program 3) (coordinate : Program 1) (fuel : Program 2) : Program 2 :=
  .composition predecessor ![
    .composition (scanWitness direct) ![fuel, atEndpoint coordinate 1, atEndpoint coordinate 0] ]

/-- Acceptance always checks the selected witness on the same actual
multiset coordinates, even at zero fuel. -/
def multisetEarlier (direct : Program 3) (coordinate : Program 1) (fuel : Program 2) : Program 2 :=
  .composition direct ![atEndpoint coordinate 1, chosenWitness direct coordinate fuel,
    atEndpoint coordinate 0]

def compareConstructors (direct : Program 3) (Q : ConstructorPrograms)
    (baseFuel extrasFuel : Program 2) : Program 2 :=
  either (rankEarlier Q)
    (conjunction (rankSame Q)
      (either (multisetEarlier direct Q.base baseFuel)
        (conjunction (baseSame Q)
          (either labelEarlier
            (conjunction labelSame (multisetEarlier direct Q.extras extrasFuel))))))

def Accepted {α : Type} (p : Program 2) (x' x : OTerm α) : Formula α :=
  programGraph p (suc z) ![x',x]

def comparisonCases {α : Type} (direct : Program 3) (Q : ConstructorPrograms)
    (baseFuel extrasFuel : Program 2) (x' x : OTerm α) : Formula α :=
  Accepted (rankEarlier Q) x' x ⊔
    (Accepted (rankSame Q) x' x ⊓
      (Accepted (multisetEarlier direct Q.base baseFuel) x' x ⊔
        (Accepted (baseSame Q) x' x ⊓
          (Accepted labelEarlier x' x ⊔
            (Accepted labelSame x' x ⊓ Accepted (multisetEarlier direct Q.extras extrasFuel) x' x)))))

def ConstructorComparisonCases : Prop :=
  ∀ (direct : Program 3) (Q : ConstructorPrograms) (baseFuel extrasFuel : Program 2)
    (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x' x : OTerm α),
    Nonempty (Derivation body Γ (Accepted (compareConstructors direct Q baseFuel extrasFuel) x' x)) →
    Nonempty (Derivation body Γ (comparisonCases direct Q baseFuel extrasFuel x' x))

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

structure BelowRows (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) : Prop where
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

def ConstructorBelowRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) (baseFuel extrasFuel : Program 2),
    RankLabelRows A c P Q N → Q.label = constructorLabel → Q.omega = ordinaryHeader →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q baseFuel extrasFuel →
    BelowRows A c P Q N

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
