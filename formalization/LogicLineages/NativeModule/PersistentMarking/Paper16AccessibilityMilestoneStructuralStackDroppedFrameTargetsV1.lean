module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets

/-! Keep the two original lexical drop calls next to the matched binder prefix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1
  (prefixFrameGuard stackLexicalContext)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (matrixContextAt OpenLexicalMatrixContextPush)

def dropFrameSource : Program 4 := binary dropContext (.projection 1) (.projection 2)
def dropFrameDest : Program 4 := binary dropContext (.projection 1) (.projection 3)
def dropFramePair : Program 4 := consOf dropFrameSource dropFrameDest

def droppedFrameGuard (scalar : Program 1) : Program 4 :=
  .composition (prefixFrameGuard scalar) ![.projection 0,dropFramePair]

def lexicalStackFrame (scalar : Program 1) : Program 4 :=
  conjunction (stackLexicalContext scalar) (droppedFrameGuard scalar)

def DroppedFrameReports : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth src dst rawSrc rawDst : OTerm α),
    G B Γ dropContext rawSrc ![depth,src] →
    G B Γ dropContext rawDst ![depth,dst] →
    (G B Γ (droppedFrameGuard scalar) (suc z) ![entries,depth,src,dst] ↔
      G B Γ (checkedFrame scalar) (suc z) ![frameTerm rawSrc rawDst entries])

def DroppedFrameCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth src dst : OTerm α) (goal : Formula α),
    G B Γ (droppedFrameGuard scalar) (suc z) ![entries,depth,src,dst] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rawSrc rawDst : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ dropContext rawSrc ![depth.relabel j,src.relabel j] →
      G B Δ dropContext rawDst ![depth.relabel j,dst.relabel j] →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm rawSrc rawDst (entries.relabel j)] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def LexicalStackFrameIntro : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries src dst : OTerm α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst entries] →
    Nonempty (Derivation B Γ (matrixContextAt (lexicalStackFrame scalar) entries z src dst))

def LexicalStackFramePush : Prop := ∀ scalar, OpenLexicalMatrixContextPush (lexicalStackFrame scalar)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1
