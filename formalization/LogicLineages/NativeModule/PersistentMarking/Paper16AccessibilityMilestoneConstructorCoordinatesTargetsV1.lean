module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarTargets
public import LogicLineages.PersistentMarking.NumberedWindowCopyAlgorithm
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanDefinitions

/-! The header, head-rank and label programs for the constructor order (L). The
coordinates inspect the original least representative without repacking its
fields. The natural rank table is computed from the fixed window's admitted
heads. Zero is the total default outside the table; the bound covers it as
well. The targets recover the head recognizer from either literal header and
supply the rank and label fields of the frozen constructor induction. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- An ordinary head has label ω. -/
def ordinaryHeader : Program 1 := applyUnary (header 4 2) rawLeast

/-- A numbered head has the finite label stored in its third raw field. -/
def numberedHeader : Program 1 := applyUnary (header 5 5) rawLeast

def constructorHead : Program 1 := branch numberedHeader ordinaryHeader (literal 1 1)

def headCode : Program 1 := applyUnary (field 0) rawLeast

def rankTable (S : Spine.Signature) (K : List Ty) : List (Nat × Nat) :=
  (fixed S K).window.2.filterMap fun code =>
    (NumberedWindowCopyAlgorithm.rank S.entries code).map fun rank => (code, rank)

def rankQuery (code : Nat) : Program 1 :=
  .composition equalityTest ![headCode, literal 1 code]

def rankDispatch : List (Nat × Nat) → Program 1
  | [] => literal 1 0
  | (code, rank) :: rest =>
    branch (rankQuery code) (rankDispatch rest) (literal 1 rank)

def rankBound : List (Nat × Nat) → Nat
  | [] => 1
  | (_, rank) :: rest => max (rank + 1) (rankBound rest)

def headRank (S : Spine.Signature) (K : List Ty) : Program 1 := rankDispatch (rankTable S K)

def headRankBound (S : Spine.Signature) (K : List Ty) : Nat := rankBound (rankTable S K)

def finiteLabelValue : Program 1 := applyUnary (field 2) rawLeast

def onAddress (p : Program 1) : Program 2 := .composition p (fun _ : Fin 1 => .projection 1)

def finiteLabelTest : Program 2 :=
  .composition ltTest ![onAddress finiteLabelValue, .projection 0]

def constructorLabel : Program 2 :=
  branch (onAddress numberedHeader) (constantZero 2) finiteLabelTest

def HeadFromHeader : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x k : OTerm α) (tag arity : Nat),
    (tag, arity) ∈ ([(4, 2), (5, 5)] : List (Nat × Nat)) →
    Nonempty (Derivation body Γ (programGraph rawLeast k ![x])) →
    Nonempty (Derivation body Γ (headerAt tag arity k)) →
    Nonempty (Derivation body Γ (atom constructorHead x))

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

structure RankLabelRows (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) : Prop where
  rankTotal : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    (∀ r : Nat, r < N → D A.presentation c (rankIs Q r x :: Γ) goal) →
    D A.presentation c Γ goal
  labelCases : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c (atom Q.omega x :: Γ) goal →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (labelBelow Q (suc n) (x.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  labelZero : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (labelBelow Q z x) → D A.presentation c Γ ⊥

def ConstructorRankLabelRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (P : StackPrograms) (Q : ConstructorPrograms),
    P.head = constructorHead → Q.rank = headRank S K → Q.label = constructorLabel →
    Q.omega = ordinaryHeader → ∀ c : Nat, RankLabelRows A c P Q (headRankBound S K)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
