module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2

/-! Original physical focus introduction at the head, and preservation
under any common skipped source head at an arbitrary object index. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)

def OpenContextFocusHere : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b tail : OTerm α),
    D B Γ (programGraph contextFocus (rawCons a b) ![z,rawCons a tail,rawCons b tail])

def OpenContextFocusSkip : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head position left right out : OTerm α),
    D B Γ (programGraph contextFocus out ![position,left,right]) →
    D B Γ (programGraph contextFocus out ![suc position,rawCons head left,rawCons head right])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardTargetsV1
