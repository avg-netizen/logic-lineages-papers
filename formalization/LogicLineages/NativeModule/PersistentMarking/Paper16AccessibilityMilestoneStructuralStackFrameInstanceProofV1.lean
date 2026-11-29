module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Open reports on the selected stack graph at frozen target SHA-256
`ef6f150a7aed4905dca237c188036f8d4b4b4f8465219c9c6654118c5bf437ba`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult rawLeast)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (graph3Rename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_StackFrameReads)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1
open Paper16AccessibilityMilestoneStructuralStackTargetsV2
  (atInput stackIdentity stackInstance stackGuard stackPush StackBoundaryRows)
open Paper16AccessibilityMilestoneStructuralStackProofV2 (exact_ConcreteStackBoundaryRows)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_FrameInstanceBoundary : FrameInstanceBoundary := by
  intro S K W A c seed head argument
  obtain ⟨free,bottom,empty,bound⟩ := exact_ConcreteStackBoundaryRows S K W A c
    (frameInstanceCore A.least (cursorSeed seed)) head argument
  exact ⟨free,bottom,empty,bound⟩

theorem exact_FrameInstancePositive : FrameInstancePositive := by
  intro scalar core B α Γ src dst bare q r
  let frame := frameTerm src dst bare
  let xs : Fin 3 → OTerm α := ![frame,q,r]
  let guard := stackGuard scalar
  have present : G B Γ (.projection 0) frame xs := projectionValue 0 xs
  constructor
  · intro accepted
    have inner := successorBranchElim (.projection 0) stackIdentity (conjunction core guard)
      (suc z) _ xs present accepted
    obtain ⟨parts⟩ := conjunctionRecover core guard xs inner
    exact ⟨⟨Derivation.conjunctionLeft parts⟩,⟨Derivation.conjunctionRight parts⟩⟩
  · rintro ⟨computed,valid⟩
    exact successorBranchIntro (.projection 0) stackIdentity (conjunction core guard)
      (suc z) _ xs present (conjunctionAccept core guard xs computed valid)

private theorem atInputValue (p : Program 1) (i : Fin 3) (out : OTerm α) (tape : Fin 3 → OTerm α)
    (held : G B Γ p out ![tape i]) : G B Γ (atInput p i) out tape := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out tape ![tape i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i tape

private theorem pair {n : Nat} (p q : Program n) (x y : OTerm α) (xs : Fin n → OTerm α)
    (left : G B Γ p x xs) (right : G B Γ q y xs) :
    ∀ i, G B Γ ((![p,q] : Fin 2 → Program n) i) ((![x,y] : Fin 2 → OTerm α) i) xs := by
  intro i
  exact Fin.cases left (Fin.cases right (fun k => Fin.elim0 k)) i

private theorem compare (p q : Program 3) (x y : OTerm α) (xs : Fin 3 → OTerm α)
    (left : G B Γ p x xs) (right : G B Γ q y xs) :
    G B Γ (.composition equalityTest ![p,q]) (suc z) xs ↔
      Nonempty (Derivation B Γ (eqn x y)) := by
  have reports := pair p q x y xs left right
  exact ⟨fun held => equalityOfAcceptance x y
      (compositionRecover equalityTest ![p,q] (suc z) xs ![x,y] held reports),
    fun eq => compositionValue equalityTest ![p,q] (suc z) xs ![x,y] (equalityOfEqual x y eq) reports⟩

private theorem forceOutput (p q : Program 3) (e x y expected : OTerm α)
    (actual : G B Γ q expected ![e,x,y])
    (held : G B Γ (.composition equalityTest ![p,q]) (suc z) ![e,x,y]) :
    G B Γ p expected ![e,x,y] := by
  apply programCases p ![e,x,y] (programGraph p expected ![e,x,y])
  intro β j Δ val keep report
  rw [tripleInputsRename] at report
  rw [graph3Rename]
  have exactExpected := renameInto actual j Δ keep
  rw [graph3Rename] at exactExpected
  have accepted := renameInto held j Δ keep
  simp only [graph3Rename,sucRelabel,zRelabel] at accepted
  have same := (compare p q val (expected.relabel j) ![e.relabel j,x.relabel j,y.relabel j]
    report exactExpected).mp accepted
  exact outputTransport p val (expected.relabel j) ![e.relabel j,x.relabel j,y.relabel j] same report

theorem exact_FrameInstanceReports : FrameInstanceReports := by
  intro least seed B α Γ src dst bare q r qctx rctx qty rty raw child selected qReport rReport run
  let frame := frameTerm src dst bare
  let xs : Fin 3 → OTerm α := ![frame,q,r]
  let p := frameLeast least seed
  let outCheck : Program 3 := .composition equalityTest ![p,frameResultKey]
  obtain ⟨srcGot,dstGot,bareGot⟩ := exact_StackFrameReads B α Γ src dst bare
  obtain ⟨qReport⟩ := qReport
  obtain ⟨rReport⟩ := rReport
  let qc := Derivation.conjunctionRight qReport
  let rc := Derivation.conjunctionRight rReport
  let qTail := Derivation.conjunctionRight qc
  let rTail := Derivation.conjunctionRight rc
  have qContext := atInputValue rawContext 1 qctx xs ⟨Derivation.conjunctionLeft qc⟩
  have rContext := atInputValue rawContext 2 rctx xs ⟨Derivation.conjunctionLeft rc⟩
  have qType := atInputValue rawResult 1 qty xs ⟨Derivation.conjunctionLeft qTail⟩
  have rType := atInputValue rawResult 2 rty xs ⟨Derivation.conjunctionLeft rTail⟩
  have qRaw := atInputValue rawLeast 1 raw xs ⟨Derivation.conjunctionRight qTail⟩
  have rRaw := atInputValue rawLeast 2 child xs ⟨Derivation.conjunctionRight rTail⟩
  have source := atInputValue frameSource 0 src xs srcGot
  have destination := atInputValue frameDestination 0 dst xs dstGot
  have contents := atInputValue frameContents 0 bare xs bareGot
  have e₁ := compare (atInput frameSource 0) (atInput rawContext 1) src qctx xs source qContext
  have e₂ := compare (atInput frameDestination 0) (atInput rawContext 2) dst rctx xs destination rContext
  have e₃ := compare (atInput rawResult 1) (atInput rawResult 2) qty rty xs qType rType
  have changed : G B Γ (frameRawCall seed) selected xs :=
    compositionValue seed ![atInput frameContents 0,atInput rawLeast 1] selected xs ![bare,raw] run
      (pair (atInput frameContents 0) (atInput rawLeast 1) bare raw xs contents qRaw)
  let args : Fin 3 → Program 3 := ![atInput frameDestination 0,atInput rawResult 1,frameRawCall seed]
  let terms : Fin 3 → OTerm α := ![dst,qty,selected]
  have reports : ∀ i, G B Γ (args i) (terms i) xs := by
    intro i
    exact Fin.cases destination (Fin.cases qType (Fin.cases changed (fun k => Fin.elim0 k))) i
  have result : G B Γ frameResultKey (suc child) xs := by
    apply compositionValue .succ (fun _ : Fin 1 => atInput rawLeast 2)
      (suc child) xs ![child] (successorValue ![child])
    intro i
    obtain rfl := Fin.eq_zero i
    exact rRaw
  let remainder := conjunction typeCoordinate outCheck
  constructor
  · intro held
    obtain ⟨point⟩ := conjunctionRecover sourceCoordinate (conjunction targetCoordinate remainder) xs held
    obtain ⟨target⟩ := conjunctionRecover targetCoordinate remainder xs ⟨Derivation.conjunctionRight point⟩
    obtain ⟨typed⟩ := conjunctionRecover typeCoordinate outCheck xs ⟨Derivation.conjunctionRight target⟩
    have stored := forceOutput p frameResultKey frame q r (suc child) result ⟨Derivation.conjunctionRight typed⟩
    exact ⟨e₁.mp ⟨Derivation.conjunctionLeft point⟩,e₂.mp ⟨Derivation.conjunctionLeft target⟩,
      e₃.mp ⟨Derivation.conjunctionLeft typed⟩,
      compositionRecover least args (suc child) xs terms stored reports⟩
  · rintro ⟨srcEq,dstEq,tyEq,picked⟩
    have stored := compositionValue least args (suc child) xs terms picked reports
    have checked := (compare p frameResultKey (suc child) (suc child) xs stored result).mpr ⟨refl _⟩
    exact conjunctionAccept sourceCoordinate (conjunction targetCoordinate remainder) xs (e₁.mpr srcEq)
      (conjunctionAccept targetCoordinate remainder xs (e₂.mpr dstEq)
        (conjunctionAccept typeCoordinate outCheck xs (e₃.mpr tyEq) checked))

#print axioms exact_FrameInstanceBoundary
#print axioms exact_FrameInstancePositive
#print axioms exact_FrameInstanceReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
