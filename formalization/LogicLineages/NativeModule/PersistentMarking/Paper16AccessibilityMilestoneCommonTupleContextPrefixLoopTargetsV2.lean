module
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationMotiveProof

/-! The original two-list prefix recursion has exactly the same object
outputs as the original skip iterator at the actual paired initial state. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne pairedPrefix)

def OpenContextPrefixFromLoop : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (position left right out : OTerm α),
    D B Γ (programGraph (tickLoop skipOne) out ![position,rawCons left right]) →
    D B Γ (programGraph pairedPrefix out ![position,left,right])

def OpenContextPrefixToLoop : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (position left right out : OTerm α),
    D B Γ (programGraph pairedPrefix out ![position,left,right]) →
    D B Γ (programGraph (tickLoop skipOne) out ![position,rawCons left right])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2
