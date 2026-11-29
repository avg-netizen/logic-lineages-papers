module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1

/-! An accepted stack fold certifies every current entry as a physical cell. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldCell (cellGood)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameStep typedFrameFold)

def TypedFrameStepEntryCell : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entry previous dst src : OTerm α),
    G B Γ (typedFrameStep scalar) (suc src) ![entry,previous,dst] →
    G B Γ cellGood (suc z) ![entry]

def TypedFrameFoldEntryCell : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entry code tail src dst : OTerm α),
    Nonempty (Derivation B Γ (consGraph code entry tail)) →
    G B Γ (typedFrameFold scalar) (suc src) ![code,dst] →
    G B Γ cellGood (suc z) ![entry]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellTargetsV1
