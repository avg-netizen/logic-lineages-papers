module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

/-! A nonempty simultaneous instance uses the complete admitted frame. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows atInput stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedStack)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def admittedFrame (scalar : Program 1) : Program 1 :=
  conjunction (exactBody 3) (checkedFrame scalar)

def admittedFrameCore (scalar : Program 1) (least : Program 3) (seed : Program 2) : Program 3 :=
  conjunction (atInput (admittedFrame scalar) 0) (frameInstanceCore least (cursorSeed seed))

def admittedStack (scalar ctx : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) :=
  { validatedStack scalar ctx least seed head argument with
    inst := stackInstance scalar (admittedFrameCore scalar least seed) }

def AdmittedStackBoundary : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (seed : Program 2) (head : Program 1) (argument : Program 2),
    StackBoundaryRows A c (admittedStack A.scalar A.contextGuard A.least seed head argument)

def AdmittedFrameInstance : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare q r : OTerm α),
    let frame := frameTerm src dst bare
    G B Γ (stackInstance scalar (admittedFrameCore scalar least seed)) (suc z) ![frame,q,r] ↔
      G B Γ (checkedFrame scalar) (suc z) ![frame] ∧
      G B Γ (stackInstance scalar (frameInstanceCore least (cursorSeed seed))) (suc z) ![frame,q,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1

