module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Exact sparse frame push and selectors over frozen target SHA-256
`a23ac336fe56916dc0b8d90d2954526fa463b6d921aa27f43841452cd1191156`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 hiding FramePushZero FramePushPositive
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV2 (FramePushZero FramePushPositive)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_StackFrameReads : StackFrameReads := by
  intro B α Γ src dst bare
  let tail := rawCons dst (rawCons bare z)
  let frame := frameTerm src dst bare
  obtain ⟨first⟩ := canonicalCell (body := B) (Γ := Γ) src tail
  obtain ⟨second⟩ := canonicalCell (body := B) (Γ := Γ) dst (rawCons bare z)
  obtain ⟨third⟩ := canonicalCell (body := B) (Γ := Γ) bare z
  have firstTail : G B Γ cellTail tail ![frame] :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight first)⟩
  have lastPos : G B Γ (applyUnary cellTail cellTail) (rawCons bare z) ![frame] :=
    makeUnary cellTail cellTail (rawCons bare z) frame tail
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight second)⟩ firstTail
  exact ⟨⟨Derivation.conjunctionLeft (Derivation.conjunctionRight first)⟩,
    makeUnary cellHead cellTail dst frame tail ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight second)⟩ firstTail,
    makeUnary cellHead (applyUnary cellTail cellTail) bare frame (rawCons bare z)
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight third)⟩ lastPos⟩

private theorem wire (p : Program 1) (i : Fin 4) (out : OTerm α) (tape : Fin 4 → OTerm α)
    (read : G B Γ p out ![tape i]) :
    G B Γ (frameOn p i) out tape := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out tape ![tape i] read
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i tape

private theorem wireRecover (p : Program 1) (i : Fin 4) (out : OTerm α) (tape : Fin 4 → OTerm α)
    (read : G B Γ (frameOn p i) out tape) :
    G B Γ p out ![tape i] := by
  apply compositionRecover p (fun _ : Fin 1 => .projection i) out tape ![tape i] read
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i tape

private theorem compare (p q : Program 4) (x y : OTerm α) (tape : Fin 4 → OTerm α)
    (a : G B Γ p x tape) (b : G B Γ q y tape) :
    G B Γ (.composition equalityTest ![p,q]) (suc z) tape ↔
      Nonempty (Derivation B Γ (eqn x y)) := by
  have inputs : ∀ i, G B Γ ((![p,q] : Fin 2 → Program 4) i) ((![x,y] : Fin 2 → OTerm α) i) tape := by
    intro i
    exact Fin.cases a (Fin.cases b (fun j => Fin.elim0 j)) i
  exact ⟨fun accepted => equalityOfAcceptance x y
      (compositionRecover equalityTest ![p,q] (suc z) tape ![x,y] accepted inputs),
    fun eq => compositionValue equalityTest ![p,q] (suc z) tape ![x,y] (equalityOfEqual x y eq) inputs⟩

private theorem makeFrame (ty u e out oldSrc dst oldBare : OTerm α)
    (oldSource : G B Γ previousSource oldSrc ![ty,u,e,out])
    (context : G B Γ suppliedContext dst ![ty,u,e,out])
    (bare : G B Γ previousContents oldBare ![ty,u,e,out]) :
    G B Γ newFrame (frameTerm (rawCons ty oldSrc) dst (rawCons (rawCons ty u) oldBare)) ![ty,u,e,out] := by
  let tape : Fin 4 → OTerm α := ![ty,u,e,out]
  have typeValue : G B Γ (.projection 0) ty tape := projectionValue 0 tape
  have argument : G B Γ (.projection 1) u tape := projectionValue 1 tape
  have source : G B Γ newSource (rawCons ty oldSrc) tape :=
    consOfGraph (.projection 0) previousSource ty oldSrc tape typeValue oldSource
  have entry := consOfGraph (.projection 0) (.projection 1) ty u tape typeValue argument
  have contents : G B Γ newContents (rawCons (rawCons ty u) oldBare) tape :=
    consOfGraph (consOf (.projection 0) (.projection 1)) previousContents
      (rawCons ty u) oldBare tape entry bare
  have last := consOfGraph newContents (constantZero 4) (rawCons (rawCons ty u) oldBare) z tape
    contents (constantZeroValue tape)
  have suffix := consOfGraph suppliedContext (consOf newContents (constantZero 4)) dst
    (rawCons (rawCons (rawCons ty u) oldBare) z) tape context last
  exact consOfGraph newSource (consOf suppliedContext (consOf newContents (constantZero 4)))
    (rawCons ty oldSrc) (rawCons dst (rawCons (rawCons (rawCons ty u) oldBare) z)) tape source suffix

private theorem pushReports (ty u e out oldSrc dst oldBare uty : OTerm α)
    (oldSource : G B Γ previousSource oldSrc ![ty,u,e,out])
    (context : G B Γ rawContext dst ![u])
    (bare : G B Γ previousContents oldBare ![ty,u,e,out])
    (argType : G B Γ rawResult uty ![u]) :
    G B Γ framePush (suc z) ![ty,u,e,out] ↔
      G B Γ addressGood (suc z) ![u] ∧
      Nonempty (Derivation B Γ (eqn ty uty)) ∧
      G B Γ agreesDestination (suc z) ![ty,u,e,out] ∧
      Nonempty (Derivation B Γ (eqn out (frameTerm (rawCons ty oldSrc) dst
        (rawCons (rawCons ty u) oldBare)))) := by
  let tape : Fin 4 → OTerm α := ![ty,u,e,out]
  let rest := conjunction agreesDestination framePushOutput
  let check := conjunction agreesType rest
  let normal := frameTerm (rawCons ty oldSrc) dst (rawCons (rawCons ty u) oldBare)
  have built := makeFrame ty u e out oldSrc dst oldBare oldSource (wire rawContext 1 dst tape context) bare
  have eqType := compare (.projection 0) suppliedType ty uty tape (projectionValue 0 tape)
    (wire rawResult 1 uty tape argType)
  have eqFrame := compare (.projection 3) newFrame out normal tape (projectionValue 3 tape) built
  constructor
  · intro held
    obtain ⟨pair⟩ := conjunctionRecover (frameOn addressGood 1) check tape held
    obtain ⟨typed⟩ := conjunctionRecover agreesType rest tape ⟨Derivation.conjunctionRight pair⟩
    obtain ⟨same⟩ := conjunctionRecover agreesDestination framePushOutput tape
      ⟨Derivation.conjunctionRight typed⟩
    exact ⟨wireRecover addressGood 1 (suc z) tape ⟨Derivation.conjunctionLeft pair⟩,
      eqType.mp ⟨Derivation.conjunctionLeft typed⟩, ⟨Derivation.conjunctionLeft same⟩,
      eqFrame.mp ⟨Derivation.conjunctionRight same⟩⟩
  · rintro ⟨valid, typed, destination, outEq⟩
    exact conjunctionAccept (frameOn addressGood 1) check tape (wire addressGood 1 (suc z) tape valid)
      (conjunctionAccept agreesType rest tape (eqType.mpr typed)
        (conjunctionAccept agreesDestination framePushOutput tape destination (eqFrame.mpr outEq)))

theorem exact_FramePushZero : FramePushZero := by
  intro B α Γ ty u out dst uty context argType
  let tape : Fin 4 → OTerm α := ![ty,u,z,out]
  have empty : G B Γ (.projection 2) z tape := projectionValue 2 tape
  have output : G B Γ suppliedContext dst tape := wire rawContext 1 dst tape context
  have init : G B Γ previousSource dst tape := zeroBranchIntro (.projection 2) suppliedContext
    (frameOn frameSource 2) dst tape empty output
  have contents : G B Γ previousContents z tape := zeroBranchIntro (.projection 2) (constantZero 4)
    (frameOn frameContents 2) z tape empty (constantZeroValue tape)
  have one : G B Γ (constantOne 4) (suc z) tape := by
    apply compositionValue .succ (fun _ : Fin 1 => constantZero 4) (suc z) tape ![z] (successorValue ![z])
    intro i
    obtain rfl := Fin.eq_zero i
    exact constantZeroValue tape
  have permitted : G B Γ agreesDestination (suc z) tape := zeroBranchIntro (.projection 2) (constantOne 4)
    sameDestination (suc z) tape empty one
  have packed := pushReports ty u z out dst dst z uty init context contents argType
  exact ⟨fun accepted =>
      let result := packed.mp accepted
      ⟨result.1, result.2.1, result.2.2.2⟩,
    fun h => packed.mpr ⟨h.1, h.2.1, permitted, h.2.2⟩⟩

theorem exact_FramePushPositive : FramePushPositive := by
  intro B α Γ ty u out dst uty priorFrom priorTo priorBare context argType
  let frame := frameTerm priorFrom priorTo priorBare
  let tape : Fin 4 → OTerm α := ![ty,u,frame,out]
  have present : G B Γ (.projection 2) frame tape := projectionValue 2 tape
  obtain ⟨source,destination,oldContents⟩ := exact_StackFrameReads B α Γ priorFrom priorTo priorBare
  have old : G B Γ previousSource priorFrom tape := successorBranchIntro (.projection 2) suppliedContext
    (frameOn frameSource 2) priorFrom _ tape present (wire frameSource 2 priorFrom tape source)
  have bare : G B Γ previousContents priorBare tape := successorBranchIntro (.projection 2) (constantZero 4)
    (frameOn frameContents 2) priorBare _ tape present (wire frameContents 2 priorBare tape oldContents)
  have compatible := compare (frameOn frameDestination 2) suppliedContext priorTo dst tape
    (wire frameDestination 2 priorTo tape destination) (wire rawContext 1 dst tape context)
  have packed := pushReports ty u frame out priorFrom dst priorBare uty old context bare argType
  constructor
  · intro all
    obtain ⟨valid,typeEq,dstCheck,eq⟩ := packed.mp all
    have compareDst := successorBranchElim (.projection 2) (constantOne 4) sameDestination
      (suc z) _ tape present dstCheck
    exact ⟨valid,typeEq,compatible.mp compareDst,eq⟩
  · rintro ⟨valid,typeEq,same,eq⟩
    exact packed.mpr ⟨valid,typeEq,successorBranchIntro (.projection 2) (constantOne 4) sameDestination
      (suc z) _ tape present (compatible.mpr same),eq⟩

#print axioms exact_StackFrameReads
#print axioms exact_FramePushZero
#print axioms exact_FramePushPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
