module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Typed-entry reports and the actual admitted frame fold.
Frozen target SHA-256 `a31a433a54eddd60790d03cd463d139b1bbbf95afa432f7b82e75a24884fb1c9`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem called {n : Nat} (P : Program 1) (Q : Program n) (out val : OTerm α)
    (xs : Fin n → OTerm α) (outer : G B Γ P out ![val]) (inner : G B Γ Q val xs) :
    G B Γ (callOne P Q) out xs := by
  apply compositionValue P (fun _ : Fin 1 => Q) out xs ![val] outer
  intro i
  obtain rfl := Fin.eq_zero i
  exact inner

private theorem comparison (p q : Program 3) (x y : OTerm α) (xs : Fin 3 → OTerm α)
    (hp : G B Γ p x xs) (hq : G B Γ q y xs) :
    G B Γ (binary equalityTest p q) (suc z) xs ↔
      Nonempty (Derivation B Γ (eqn x y)) := by
  have reads (i : Fin 2) : G B Γ ((![p,q] : Fin 2 → Program 3) i) ((![x,y] : Fin 2 → OTerm α) i) xs :=
    Fin.cases hp (Fin.cases hq (fun j => Fin.elim0 j)) i
  exact ⟨fun h => equalityOfAcceptance x y
      (compositionRecover equalityTest ![p,q] (suc z) xs ![x,y] h reads),
    fun h => compositionValue equalityTest ![p,q] (suc z) xs ![x,y] (equalityOfEqual x y h) reads⟩

private theorem scalarRoute (scalar : Program 1) (ty arg tail dst : OTerm α) :
    G B Γ (callOne scalar entryArg) (suc z) ![rawCons ty arg,tail,dst] ↔
      G B Γ scalar (suc z) ![arg] := by
  let xs : Fin 3 → OTerm α := ![rawCons ty arg,tail,dst]
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) ty arg
  have source : G B Γ entryArg arg xs :=
    called cellTail (.projection 0) arg (rawCons ty arg) xs
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight pair)⟩ (projectionValue 0 xs)
  exact ⟨fun h => compositionRecover scalar (fun _ : Fin 1 => entryArg) (suc z) xs ![arg] h
      (fun i => by
        obtain rfl := Fin.eq_zero i
        exact source),
    fun h => called scalar entryArg (suc z) arg xs h source⟩

theorem exact_TypedFrameEntryRows : TypedFrameEntryRows := by
  intro scalar B α Γ ty arg tail dst actCtx actTy raw report
  let xs : Fin 3 → OTerm α := ![rawCons ty arg,tail,dst]
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) ty arg
  have recognized : G B Γ (entryField cellGood) (suc z) xs :=
    called cellGood (.projection 0) (suc z) (rawCons ty arg) xs
      ⟨Derivation.conjunctionLeft pair⟩ (projectionValue 0 xs)
  have binder : G B Γ entryType ty xs :=
    called cellHead (.projection 0) ty (rawCons ty arg) xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight pair)⟩ (projectionValue 0 xs)
  have value : G B Γ entryArg arg xs :=
    called cellTail (.projection 0) arg (rawCons ty arg) xs
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight pair)⟩ (projectionValue 0 xs)
  obtain ⟨fields⟩ := report
  let ofContext := callOne rawContext entryArg
  let ofType := callOne rawResult entryArg
  have realContext : G B Γ ofContext actCtx xs :=
    called rawContext entryArg actCtx arg xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight fields)⟩ value
  have realType : G B Γ ofType actTy xs :=
    called rawResult entryArg actTy arg xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight fields))⟩ value
  let C := binary equalityTest ofContext (.projection 2)
  let T := binary equalityTest ofType entryType
  let I := callOne scalar entryArg
  have ctxEq := comparison ofContext (.projection 2) actCtx dst xs realContext (projectionValue 2 xs)
  have tyEq := comparison ofType entryType actTy ty xs realType binder
  have typed := scalarRoute (B := B) (Γ := Γ) scalar ty arg tail dst
  constructor
  · intro held
    obtain ⟨rest⟩ := conjunctionRecover (entryField cellGood) (conjunction I (conjunction C T)) xs held
    obtain ⟨checked⟩ := conjunctionRecover I (conjunction C T) xs ⟨Derivation.conjunctionRight rest⟩
    obtain ⟨matchEq⟩ := conjunctionRecover C T xs ⟨Derivation.conjunctionRight checked⟩
    exact ⟨typed.mp ⟨Derivation.conjunctionLeft checked⟩,
      ctxEq.mp ⟨Derivation.conjunctionLeft matchEq⟩,tyEq.mp ⟨Derivation.conjunctionRight matchEq⟩⟩
  · rintro ⟨guard,contextEq,typeEq⟩
    exact conjunctionAccept (entryField cellGood) (conjunction I (conjunction C T)) xs recognized
      (conjunctionAccept I (conjunction C T) xs (typed.mpr guard)
        (conjunctionAccept C T xs (ctxEq.mpr contextEq) (tyEq.mpr typeEq)))

theorem exact_TypedFrameFoldNil : TypedFrameFoldNil := by
  intro scalar B α Γ dst
  exact nilValue .succ (typedFrameStep scalar) (suc dst) ![dst] (successorValue ![dst])

theorem exact_TypedFrameFoldCons : TypedFrameFoldCons := by
  intro scalar B α Γ ty arg tail code src dst raw took address valid rest
  let cell := rawCons ty arg
  let xs : Fin 3 → OTerm α := ![cell,suc src,dst]
  let prev := callOne predecessor (.projection 1 : Program 3)
  let output := callOne .succ (consOf entryType prev)
  obtain ⟨fields⟩ := canonicalCell (body := B) (Γ := Γ) ty arg
  have check := (exact_TypedFrameEntryRows scalar B α Γ ty arg (suc src) dst dst ty raw address).mpr
    ⟨valid,⟨refl dst⟩,⟨refl ty⟩⟩
  have binder : G B Γ entryType ty xs :=
    called cellHead (.projection 0) ty cell xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight fields)⟩ (projectionValue 0 xs)
  have lower : G B Γ prev src xs :=
    called predecessor (.projection 1) src (suc src) xs (predecessorSuccessor src) (projectionValue 1 xs)
  have pushed : G B Γ (consOf entryType prev) (rawCons ty src) xs :=
    consOfGraph entryType prev ty src xs binder lower
  have candidate : G B Γ output (suc (rawCons ty src)) xs :=
    called .succ (consOf entryType prev) (suc (rawCons ty src)) (rawCons ty src) xs (successorValue ![_]) pushed
  have accepted : G B Γ (typedFrameStep scalar) (suc (rawCons ty src)) xs :=
    successorBranchIntro (.projection 1) (constantZero 3)
      (branch (typedFrameEntry scalar) (constantZero 3) output) _ src xs (projectionValue 1 xs)
      (successorBranchIntro (typedFrameEntry scalar) (constantZero 3) output _ z xs check candidate)
  exact consValue .succ (typedFrameStep scalar) code cell tail (suc src) (suc (rawCons ty src)) ![dst]
    took rest accepted

#print axioms exact_TypedFrameEntryRows
#print axioms exact_TypedFrameFoldNil
#print axioms exact_TypedFrameFoldCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameProofV2

