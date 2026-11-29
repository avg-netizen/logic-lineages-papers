module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonTargetsV1

/-! A positive raw hop decoded from the original Stat child path
replays on the original wrapped checker at the same physical tape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (statRaw)

def OpenStatChildRaw : Prop :=
  ∀ (i cv tv : Program 1) (test middle : Program 5) (L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    D B Γ (programGraph (rawWithTarget i cv tv (nonStatRaw middle) L) (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (programGraph (statRaw cv tv test middle) (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildRawTargetsV1
