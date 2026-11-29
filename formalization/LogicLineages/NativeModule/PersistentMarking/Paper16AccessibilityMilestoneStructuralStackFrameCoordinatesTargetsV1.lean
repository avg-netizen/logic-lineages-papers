module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1

/-! The actual positive frame instance retains the source context and accepted result. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameCoordinatesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance stackGuard)

def FrameCoordinates : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare b w ctx ty raw : OTerm α),
    Nonempty (Derivation B Γ (addressReport b ctx ty raw)) →
    G B Γ (stackInstance scalar (frameInstanceCore least seed)) (suc z)
      ![frameTerm src dst bare,b,w] →
    Nonempty (Derivation B Γ (eqn ctx src)) ∧ G B Γ scalar (suc z) ![w]

def FrameGuardForBound : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (e b w ctx ty idx : OTerm α),
    Nonempty (Derivation B Γ
      (addressReport b ctx ty (NumberedWindowInternalLiteralSingletonBoundOpenRowsProof.boundTerm ty idx))) →
    G B Γ scalar (suc z) ![w] →
    G B Γ (stackGuard scalar) (suc z) ![e,b,w]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameCoordinatesTargetsV1
