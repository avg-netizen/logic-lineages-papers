module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1

/-! Introduce a positive instance using its actual typed frame and least. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedInstanceIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (freeSource bottomSource)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

def AdmittedFrameInstanceIntro : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare ty q r raw image selected : OTerm α),
    let frame := frameTerm src dst bare
    G B Γ (checkedFrame scalar) (suc z) ![frame] →
    Nonempty (Derivation B Γ (addressReport q src ty raw)) →
    Nonempty (Derivation B Γ (addressReport r dst ty selected)) →
    G B Γ scalar (suc z) ![r] →
    (G B Γ freeSource z ![q] ∨ G B Γ freeSource (suc z) ![r]) →
    (G B Γ bottomSource z ![q] ∨ G B Γ bottomSource (suc z) ![r]) →
    G B Γ (cursorSeed seed) image ![bare,raw] →
    G B Γ least (suc selected) ![dst,ty,image] →
    G B Γ (stackInstance scalar (admittedFrameCore scalar least seed)) (suc z) ![frame,q,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedInstanceIntroTargetsV1
