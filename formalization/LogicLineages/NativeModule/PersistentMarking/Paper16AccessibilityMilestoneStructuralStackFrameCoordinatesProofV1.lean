module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameCoordinatesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Exact coordinate retention and the bound guard. Frozen target SHA-256
`e2bd72103319a6712c59c5452aecd27d2a5a892b60461ec49923f39f9ce48b05`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (atomSource freeSource bottomSource storedTypeFits)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawLeast rawResult)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparsePathEnvelope (applyUnary nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft rejectRight)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameCoordinatesTargetsV1
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstancePositive)
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_StackFrameReads)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput retainAtom stackGuard)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem wire (p : Program 1) (i : Fin 3) (out : OTerm α) (xs : Fin 3 → OTerm α) :
    G B Γ (atInput p i) out xs ↔ G B Γ p out ![xs i] := by
  have inlet : ∀ j : Fin 1, G B Γ (.projection i) ((![xs i] : Fin 1 → OTerm α) j) xs := by
    intro j
    obtain rfl := Fin.eq_zero j
    exact projectionValue i xs
  exact ⟨fun h => compositionRecover p _ out xs ![xs i] h inlet,
    fun h => compositionValue p _ out xs ![xs i] h inlet⟩

theorem exact_FrameCoordinates : FrameCoordinates := by
  intro scalar least seed B α Γ src dst bare b w ctx ty raw bAddr held
  let core := frameInstanceCore least seed
  let e := frameTerm src dst bare
  let xs : Fin 3 → OTerm α := ![e,b,w]
  obtain ⟨body,guard⟩ :=
    (exact_FrameInstancePositive scalar core B α Γ src dst bare b w).mp held
  obtain ⟨checks⟩ := conjunctionRecover sourceCoordinate
    (conjunction targetCoordinate (conjunction typeCoordinate
      (.composition equalityTest ![frameLeast least seed,frameResultKey]))) xs body
  obtain ⟨address⟩ := bAddr
  have source := (wire frameSource 0 src xs).mpr (exact_StackFrameReads B α Γ src dst bare).1
  have context := (wire rawContext 1 ctx xs).mpr
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight address)⟩
  have test := compositionRecover equalityTest ![atInput frameSource 0,atInput rawContext 1]
    (suc z) xs ![src,ctx] ⟨Derivation.conjunctionLeft checks⟩ (fun i =>
      Fin.cases source (Fin.cases context (fun j => Fin.elim0 j)) i)
  have exactContext := (equalityOfAcceptance src ctx test).map symm
  obtain ⟨guard⟩ := conjunctionRecover (atInput scalar 2)
    (conjunction (retainAtom freeSource) (retainAtom bottomSource)) xs guard
  exact ⟨exactContext,(wire scalar 2 (suc z) xs).mp ⟨Derivation.conjunctionLeft guard⟩⟩

private theorem rejectBound (tag arity : Nat) (different : 1 ≠ tag)
    (b ty idx : OTerm α)
    (good : G B Γ addressGood (suc z) ![b])
    (key : G B Γ rawLeast (boundTerm ty idx) ![b]) :
    G B Γ (atomSource tag arity) z ![b] := by
  let header := nodeGood (literal 1 tag) arity
  let test := applyUnary header rawLeast
  have no : G B Γ header z ![boundTerm ty idx] :=
    exact_OpenLiteralOtherTag tag 1 arity [ty,idx] different
  have rejected : G B Γ test z ![b] := makeUnary header rawLeast z b (boundTerm ty idx) no key
  unfold atomSource
  rw [exact_DispatchControlAST.2.2.2.2.2,exact_DispatchControlAST.2.2.2.2.2]
  exact rejectRight addressGood (conjunction test storedTypeFits) ![b] good
    (rejectLeft test storedTypeFits ![b] rejected)

theorem exact_FrameGuardForBound : FrameGuardForBound := by
  intro scalar B α Γ e b w ctx ty idx bAddr wScalar
  let xs : Fin 3 → OTerm α := ![e,b,w]
  obtain ⟨address⟩ := bAddr
  have good := (show G B Γ addressGood (suc z) ![b] from ⟨Derivation.conjunctionLeft address⟩)
  have key : G B Γ rawLeast (boundTerm ty idx) ![b] :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight address))⟩
  have retained (test : Program 1) (no : G B Γ test z ![b]) : G B Γ (retainAtom test) (suc z) xs :=
    zeroBranchIntro (atInput test 1) (constantOne 3) (atInput test 2) (suc z) xs
      ((wire test 1 z xs).mpr no) (oneConstantValue xs)
  exact conjunctionAccept (atInput scalar 2) _ xs ((wire scalar 2 (suc z) xs).mpr wScalar)
    (conjunctionAccept (retainAtom freeSource) (retainAtom bottomSource) xs
      (retained freeSource (rejectBound 0 2 (by decide) b ty idx good key))
      (retained bottomSource (rejectBound 3 1 (by decide) b ty idx good key)))

#print axioms exact_FrameCoordinates
#print axioms exact_FrameGuardForBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameCoordinatesProofV1
