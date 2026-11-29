module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof

/-! Dense physical binder-list code versus literal sparse lambda code.
The extra successor in the sparse intermediate is deliberate. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def OpenDenseBinderGapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n h t : OTerm α),
    D B Γ (consGraph n h t) → D B Γ (ltF n (suc (rawCons h (suc t))))
def OpenBinderCellBelowLambda : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n d t inner : OTerm α),
    D B Γ (consGraph n d t) → D B Γ (ltF t (suc inner)) →
    D B Γ (ltF n (rawLambdaTerm d inner))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsTargetsV1
