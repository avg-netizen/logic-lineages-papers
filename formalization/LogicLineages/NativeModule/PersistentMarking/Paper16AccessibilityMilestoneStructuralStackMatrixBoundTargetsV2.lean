module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsDefinitions

/-! The simultaneous-stack bound callback at a genuine binder depth. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalNumericIteration (repeatProgram)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep cursorSeed cursorBoundSeed)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
  (singletonMatrixStage singletonMatrixValue)

def stackField (i : Nat) : Program 3 := .composition (field i) (fun _ : Fin 1 => .projection 2)
def matrixStackInitial : Program 3 := consOf (.projection 0) (constantZero 3)

def stackAfterLocal : Program 3 :=
  .composition (repeatProgram cursorStep) ![binary subtract (.projection 1) (stackField 1),matrixStackInitial]

def matrixStackRemaining : Program 3 := callOne cellHead stackAfterLocal
def matrixStackExcess : Program 3 := callOne cellTail stackAfterLocal

def matrixStackArg : Program 3 := callOne (applyUnary rawLeast boundArgumentAddress) matrixStackRemaining
def matrixRetainedIndex : Program 3 := binary addition (.projection 1) matrixStackExcess

def matrixUnboundSeed : Program 3 :=
  callOne .succ (consOf (literal 3 1) (consOf (stackField 0)
    (consOf matrixRetainedIndex (constantZero 3))))

def matrixBoundAtDepth (H : Program 2) : Program 3 :=
  branch (binary ltTest (stackField 1) (.projection 1))
    (branch matrixStackRemaining matrixUnboundSeed
      (.composition H ![matrixStackArg,.projection 1]))
    (callOne .succ (.projection 2))

def stackBoundZero : Program 3 := callOne .succ (.composition cursorBoundSeed ![.projection 0,.projection 2])

def stackMatrixBound (H : Program 2) : Program 3 :=
  branch (.projection 1) stackBoundZero (matrixBoundAtDepth H)

def stackMatrixStage (H : Program 2) : Program 4 := singletonMatrixStage (stackMatrixBound H)
def stackMatrixSeed (H : Program 2) : Program 3 := singletonMatrixValue (stackMatrixBound H)

def StackMatrixBoundAtZero : Prop :=
  ∀ (H seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (e ty idx q : OTerm α),
    G B Γ (stackMatrixBound H) (suc q) ![e,z,boundTerm ty idx] ↔
    G B Γ (cursorSeed seed) q ![e,boundTerm ty idx]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
