module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1

/-! An addressed environment retains both lexical contexts with the
actual sparse list of substitutions. The empty environment is zero. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput)

def frameTerm {α : Type} (src dst bare : OTerm α) : OTerm α :=
  rawCons src (rawCons dst (rawCons bare z))

def frameSource : Program 1 := cellHead
def frameDestination : Program 1 := applyUnary cellHead cellTail
def frameContents : Program 1 := applyUnary cellHead (applyUnary cellTail cellTail)

def frameOn (p : Program 1) (i : Fin 4) : Program 4 :=
  .composition p (fun _ : Fin 1 => .projection i)

def suppliedContext : Program 4 := frameOn rawContext 1
def suppliedType : Program 4 := frameOn rawResult 1

def previousSource : Program 4 :=
  branch (.projection 2) suppliedContext (frameOn frameSource 2)

def previousContents : Program 4 :=
  branch (.projection 2) (constantZero 4) (frameOn frameContents 2)

def sameDestination : Program 4 :=
  .composition equalityTest ![frameOn frameDestination 2,suppliedContext]

def agreesDestination : Program 4 :=
  branch (.projection 2) (constantOne 4) sameDestination

def agreesType : Program 4 :=
  .composition equalityTest ![.projection 0,suppliedType]

def newSource : Program 4 := consOf (.projection 0) previousSource

def newContents : Program 4 := consOf (consOf (.projection 0) (.projection 1)) previousContents

def newFrame : Program 4 :=
  consOf newSource (consOf suppliedContext (consOf newContents (constantZero 4)))

def framePushOutput : Program 4 := .composition equalityTest ![.projection 3,newFrame]

def framePush : Program 4 :=
  conjunction (frameOn addressGood 1)
    (conjunction agreesType (conjunction agreesDestination framePushOutput))

/-- The core of an addressed nonempty instance tests all three
physically reported coordinates and then the actual selected least. -/
def frameRawCall (seed : Program 2) : Program 3 :=
  .composition seed ![atInput frameContents 0,atInput rawLeast 1]

def frameLeast (least : Program 3) (seed : Program 2) : Program 3 :=
  .composition least ![atInput frameDestination 0,atInput rawResult 1,frameRawCall seed]

def frameResultKey : Program 3 :=
  .composition .succ (fun _ : Fin 1 => atInput rawLeast 2)

def sourceCoordinate : Program 3 :=
  .composition equalityTest ![atInput frameSource 0,atInput rawContext 1]

def targetCoordinate : Program 3 :=
  .composition equalityTest ![atInput frameDestination 0,atInput rawContext 2]

def typeCoordinate : Program 3 :=
  .composition equalityTest ![atInput rawResult 1,atInput rawResult 2]

def frameInstanceCore (least : Program 3) (seed : Program 2) : Program 3 :=
  conjunction sourceCoordinate (conjunction targetCoordinate (conjunction typeCoordinate
    (.composition equalityTest ![frameLeast least seed,frameResultKey])))

def StackFrameReads : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (src dst bare : OTerm α),
    G B Γ frameSource src ![frameTerm src dst bare] ∧
    G B Γ frameDestination dst ![frameTerm src dst bare] ∧
    G B Γ frameContents bare ![frameTerm src dst bare]

def FramePushZero : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty u out dst uty : OTerm α),
    G B Γ rawContext dst ![u] → G B Γ rawResult uty ![u] →
    G B Γ framePush (suc z) ![ty,u,z,out] ↔
      G B Γ addressGood (suc z) ![u] ∧
      Nonempty (Derivation B Γ (eqn ty uty)) ∧
      Nonempty (Derivation B Γ (eqn out (frameTerm (rawCons ty dst) dst
        (rawCons (rawCons ty u) z))))

def FramePushPositive : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u out dst uty priorFrom priorTo priorBare : OTerm α),
    G B Γ rawContext dst ![u] → G B Γ rawResult uty ![u] →
    G B Γ framePush (suc z) ![ty,u,frameTerm priorFrom priorTo priorBare,out] ↔
      G B Γ addressGood (suc z) ![u] ∧
      Nonempty (Derivation B Γ (eqn ty uty)) ∧
      Nonempty (Derivation B Γ (eqn priorTo dst)) ∧
      Nonempty (Derivation B Γ (eqn out (frameTerm (rawCons ty priorFrom) dst
        (rawCons (rawCons ty u) priorBare))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
