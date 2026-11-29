module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1

/-! The addressed structural stack on the literal selected least program. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
open Paper16AccessibilityMilestoneStructuralStackTargetsV2
  (structuralStack stackGuard stackInstance StackBoundaryRows)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def framedStack (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) : StackPrograms :=
  { structuralStack scalar (frameInstanceCore least (cursorSeed seed)) head argument with
    push := framePush }

def FrameInstanceBoundary : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (seed : Program 2) (head : Program 1) (argument : Program 2),
    StackBoundaryRows A c (framedStack A.scalar A.least seed head argument)

def FrameInstancePositive : Prop :=
  ∀ (scalar : Program 1) (core : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare q r : OTerm α),
    G B Γ (stackInstance scalar core) (suc z) ![frameTerm src dst bare,q,r] ↔
      G B Γ core (suc z) ![frameTerm src dst bare,q,r] ∧
      G B Γ (stackGuard scalar) (suc z) ![frameTerm src dst bare,q,r]

def FrameInstanceReports : Prop :=
  ∀ (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare q r qctx rctx qty rty raw child selected : OTerm α),
    Nonempty (Derivation B Γ (addressReport q qctx qty raw)) →
    Nonempty (Derivation B Γ (addressReport r rctx rty child)) →
    G B Γ seed selected ![bare,raw] →
    (G B Γ (frameInstanceCore least seed) (suc z) ![frameTerm src dst bare,q,r] ↔
      Nonempty (Derivation B Γ (eqn src qctx)) ∧
      Nonempty (Derivation B Γ (eqn dst rctx)) ∧
      Nonempty (Derivation B Γ (eqn qty rty)) ∧
      G B Γ least (suc child) ![dst,qty,selected])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1
