module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSuccessProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Proof of the typed stack codec and four structural boundary rows.
Target SHA-256
`605015e6e78fd40cae9445a19b39069161c766cf71b4f591f5cdf338be4e830b`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim zeroBranchIntro successorBranchElim)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue outputTransport valueUnique headTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual equalitySelf)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (atomSource freeSource bottomSource)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldCellSuccessProof (consToCell)
open NumberedWindowInternalSparseFieldCellTargets (certifiedCell)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (carrierOn instantiated)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne byCases nonzeroBranchElim)

attribute [local irreducible] programGraph

private abbrev Holds (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consOfValue {n : Nat} (p q : Program n) (xs : Fin n → OTerm α) (a b : OTerm α)
    (left : Holds B Γ (programGraph p a xs)) (right : Holds B Γ (programGraph q b xs)) :
    Holds B Γ (programGraph (consOf p q) (rawCons a b) xs) := by
  apply compositionValue fieldCons (Fin.cons p (Fin.cons q Fin.elim0))
    (rawCons a b) xs ![a,b] (consGraph a b)
  intro i
  exact Fin.cases left (Fin.cases right (fun k => Fin.elim0 k)) i

private theorem pushValueReport (ty u e out : OTerm α) :
    Holds B Γ (programGraph pushValue (rawCons (rawCons ty u) e) ![ty,u,e,out]) := by
  let xs : Fin 4 → OTerm α := ![ty,u,e,out]
  exact consOfValue _ _ xs _ _ (consOfValue _ _ xs _ _ (projectionValue 0 xs)
    (projectionValue 1 xs)) (projectionValue 2 xs)

theorem exact_StackPushEquation : StackPushEquation := by
  intro B α Γ ty u e out
  let xs : Fin 4 → OTerm α := ![ty,u,e,out]
  let ys : Fin 2 → OTerm α := ![out,rawCons (rawCons ty u) e]
  let ps : Fin 2 → Program 4 := ![.projection 3, pushValue]
  have arguments (i : Fin 2) : Holds B Γ (programGraph (ps i) (ys i) xs) :=
    Fin.cases (projectionValue 3 xs)
      (Fin.cases (pushValueReport ty u e out) (fun k => Fin.elim0 k)) i
  constructor
  · intro h
    exact equalityOfAcceptance out (rawCons (rawCons ty u) e)
      (compositionRecover equalityTest ps (suc z) xs ys h arguments)
  · intro h
    exact compositionValue equalityTest ps (suc z) xs ys (equalityOfEqual _ _ h) arguments

theorem exact_StackPushRead : StackPushRead := by
  intro B α Γ ty u e out accepted
  let entry := rawCons ty u
  obtain ⟨same⟩ := (exact_StackPushEquation B α Γ ty u e out).mp accepted
  have cell := outputTransport fieldCons (rawCons entry e) out ![entry,e]
    ⟨symm same⟩ (consGraph entry e)
  exact ⟨consToCell out entry e cell, consToCell entry ty u (consGraph ty u)⟩

private theorem inputIntro (p : Program 1) (i : Fin 3) (xs : Fin 3 → OTerm α)
    (d : Holds B Γ (atom p (xs i))) :
    Holds B Γ (programGraph (atInput p i) (suc z) xs) := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) (suc z) xs ![xs i] d
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem inputElim (p : Program 1) (i : Fin 3) (xs : Fin 3 → OTerm α)
    (d : Holds B Γ (programGraph (atInput p i) (suc z) xs)) :
    Holds B Γ (atom p (xs i)) := by
  apply compositionRecover p (fun _ : Fin 1 => .projection i) (suc z) xs ![xs i] d
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem identityGraph (q r : OTerm α) (xs : Fin 3 → OTerm α)
    (h₁ : xs 1 = q) (h₂ : xs 2 = r) :
    Holds B Γ (programGraph stackIdentity (suc z) xs) ↔ Holds B Γ (eqn q r) := by
  let ps : Fin 2 → Program 3 := ![.projection 1,.projection 2]
  have args : ∀ i : Fin 2, Holds B Γ (programGraph (ps i) ((![q,r] : Fin 2 → OTerm α) i) xs) := by
    rw [← h₁, ← h₂]
    intro i
    exact Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)) i
  exact ⟨fun h => equalityOfAcceptance q r (compositionRecover equalityTest ps (suc z) xs ![q,r] h args),
    fun h => compositionValue equalityTest ps (suc z) xs ![q,r] (equalityOfEqual q r h) args⟩

private theorem identityAtZero (i : Program 1) (core : Program 3) (q r : OTerm α) :
    Holds B Γ (programGraph (stackInstance i core) (suc z) ![z,q,r]) ↔ Holds B Γ (eqn q r) := by
  let xs : Fin 3 → OTerm α := ![z,q,r]
  have p : Holds B Γ (programGraph (.projection 0) z xs) := projectionValue 0 xs
  constructor
  · intro h
    exact (identityGraph q r xs rfl rfl).mp
      (zeroBranchElim (.projection 0) stackIdentity (conjunction core (stackGuard i)) (suc z) xs p h)
  · intro same
    exact zeroBranchIntro (.projection 0) stackIdentity (conjunction core (stackGuard i)) (suc z) xs p
      ((identityGraph q r xs rfl rfl).mpr same)

private theorem retained (test : Program 1) (e q r : OTerm α)
    (source : Holds B Γ (atom test q))
    (guard : Holds B Γ (programGraph (retainAtom test) (suc z) ![e,q,r])) :
    Holds B Γ (atom test r) :=
  inputElim test 2 ![e,q,r]
    (successorBranchElim (atInput test 1) (constantOne 3) (atInput test 2) (suc z) z ![e,q,r]
      (inputIntro test 1 ![e,q,r] source) guard)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem carrierBit (A : InstalledWindow S K W) (c : Nat) (q : OTerm α) :
    D A.presentation c Γ (carrierOn A c q) ↔ D A.presentation c Γ (atom A.scalar q) :=
  exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
    false c (sourceBody A.presentation c) α Γ q

private theorem nonemptyGuard (scalar : Program 1) (core : Program 3) (e q r : OTerm α)
    (nonzero : Holds B Γ (eqn e z).not)
    (accepted : Holds B Γ (programGraph (stackInstance scalar core) (suc z) ![e,q,r])) :
    Holds B Γ (programGraph (stackGuard scalar) (suc z) ![e,q,r]) := by
  let xs : Fin 3 → OTerm α := ![e,q,r]
  have rejected : Holds B Γ (programGraph (.projection 0) z xs).not := by
    obtain ⟨no⟩ := nonzero
    let control := programGraph (.projection (0 : Fin 3)) z xs
    have given : Holds B (control :: Γ) control := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have held : Holds B (control :: Γ) (programGraph (.projection 0) e xs) := projectionValue 0 xs
    obtain ⟨bad⟩ := valueUnique (.projection 0) e z xs held given
    obtain ⟨lifted⟩ := addOne control (show Holds B Γ (eqn e z).not from ⟨no⟩)
    exact ⟨Derivation.implicationIntroduction (Derivation.implicationElimination lifted bad)⟩
  obtain ⟨both⟩ := conjunctionRecover core (stackGuard scalar) xs
    (nonzeroBranchElim (.projection 0) stackIdentity (conjunction core (stackGuard scalar))
      (suc z) xs rejected accepted)
  exact ⟨Derivation.conjunctionRight both⟩

private theorem atomRow (A : InstalledWindow S K W) (c : Nat) (core : Program 3)
    (test : Program 1)
    (extract : ∀ (Δ : List (Formula α)) (e q r : OTerm α),
      D A.presentation c Δ (programGraph (stackGuard A.scalar) (suc z) ![e,q,r]) →
      D A.presentation c Δ (programGraph (retainAtom test) (suc z) ![e,q,r]))
    (e q r : OTerm α)
    (carrier : D A.presentation c Γ (carrierOn A c q))
    (tested : D A.presentation c Γ (atom test q))
    (accepted : D A.presentation c Γ (programGraph (stackInstance A.scalar core) (suc z) ![e,q,r])) :
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom test r) := by
  let B := sourceBody A.presentation c
  let E := eqn e z
  have done : Holds B Γ (carrierOn A c r ⊓ atom test r) := by
    apply byCases E
    · have eq : Holds B (E :: Γ) E := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have identity := headTransport (stackInstance A.scalar core) (suc z) e z ![q,r] eq
        (addOne E accepted)
      have same := (identityAtZero A.scalar core q r).mp identity
      have scalar := (carrierBit A c q).mp (addOne E carrier)
      obtain ⟨carr⟩ := (carrierBit A c r).mpr
        (headTransport A.scalar (suc z) q r ![] same scalar)
      obtain ⟨atomAtR⟩ := headTransport test (suc z) q r ![] same (addOne E tested)
      exact ⟨Derivation.conjunctionIntroduction carr atomAtR⟩
    · have no : Holds B (E.not :: Γ) E.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have guard := nonemptyGuard A.scalar core e q r no (addOne E.not accepted)
      obtain ⟨reports⟩ := conjunctionRecover (atInput A.scalar 2)
        (conjunction (retainAtom freeSource) (retainAtom bottomSource)) ![e,q,r] guard
      obtain ⟨carr⟩ := (carrierBit A c r).mpr
        (inputElim A.scalar 2 ![e,q,r] ⟨Derivation.conjunctionLeft reports⟩)
      have guardTest := extract (E.not :: Γ) e q r guard
      obtain ⟨atomAtR⟩ := retained test e q r (addOne E.not tested) guardTest
      exact ⟨Derivation.conjunctionIntroduction carr atomAtR⟩
  obtain ⟨done⟩ := done
  exact ⟨⟨Derivation.conjunctionLeft done⟩, ⟨Derivation.conjunctionRight done⟩⟩

private theorem bothAtoms (scalar : Program 1) (e q r : OTerm α)
    (guard : Holds B Γ (programGraph (stackGuard scalar) (suc z) ![e,q,r])) :
    Holds B Γ (programGraph (retainAtom freeSource) (suc z) ![e,q,r] ⊓
      programGraph (retainAtom bottomSource) (suc z) ![e,q,r]) := by
  obtain ⟨parts⟩ := conjunctionRecover (atInput scalar 2)
    (conjunction (retainAtom freeSource) (retainAtom bottomSource)) ![e,q,r] guard
  exact conjunctionRecover (retainAtom freeSource) (retainAtom bottomSource) ![e,q,r]
    ⟨Derivation.conjunctionRight parts⟩

theorem exact_ConcreteStackBoundaryRows : ConcreteStackBoundaryRows := by
  intro S K W A c core head argument
  constructor
  · intro α Γ e q r carr test accepted
    apply atomRow A c core freeSource ?_ e q r carr test accepted
    intro Δ e' q' r' guard
    obtain ⟨h⟩ := bothAtoms A.scalar e' q' r' guard
    exact ⟨Derivation.conjunctionLeft h⟩
  · intro α Γ e q r carr test accepted
    apply atomRow A c core bottomSource ?_ e q r carr test accepted
    intro Δ e' q' r' guard
    obtain ⟨h⟩ := bothAtoms A.scalar e' q' r' guard
    exact ⟨Derivation.conjunctionRight h⟩
  · intro α Γ q _
    exact (identityAtZero A.scalar core q q).mpr ⟨ID1Completion.InternalTagArithmeticSupportProof.refl q⟩
  · intro α Γ b w carr tested accepted
    have eq := (identityAtZero A.scalar core b w).mp accepted
    have scalar := (carrierBit A c b).mp carr
    exact ⟨(carrierBit A c w).mpr (headTransport A.scalar (suc z) b w ![] eq scalar),
      headTransport (atomSource 1 2) (suc z) b w ![] eq tested⟩

#print axioms exact_StackPushEquation
#print axioms exact_StackPushRead
#print axioms exact_ConcreteStackBoundaryRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2
