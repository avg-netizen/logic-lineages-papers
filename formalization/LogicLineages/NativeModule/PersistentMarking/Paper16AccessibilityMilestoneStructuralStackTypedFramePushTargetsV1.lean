module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1

/-! Admitted entries extend and restrict the actual original sparse frame. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

def CheckedFrameNil : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (dst : OTerm α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm dst dst z]

def CheckedFramePush : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare ty arg raw : OTerm α),
    G B Γ scalar (suc z) ![arg] →
    Nonempty (Derivation B Γ (addressReport arg dst ty raw)) →
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] →
    G B Γ (checkedFrame scalar) (suc z)
      ![frameTerm (rawCons ty src) dst (rawCons (rawCons ty arg) bare)]

def CheckedFramePop : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare ty arg : OTerm α),
    G B Γ (checkedFrame scalar) (suc z)
      ![frameTerm (rawCons ty src) dst (rawCons (rawCons ty arg) bare)] →
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushTargetsV1

