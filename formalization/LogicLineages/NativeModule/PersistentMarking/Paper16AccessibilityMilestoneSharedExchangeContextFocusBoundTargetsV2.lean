module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! A successful actual paired focus bounds both child raw codes
and the original object index by their actual sparse input lists. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)

def contextFocusBounds {α : Type} (index left right a b : OTerm α) : Formula α :=
  ltF a left ⊓ (ltF b right ⊓ (ltF index left ⊓ ltF index right))

def OpenContextFocusBounds : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (index left right a b : OTerm α),
    D B Γ (programGraph contextFocus (rawCons a b) ![index,left,right]) →
    D B Γ (contextFocusBounds index left right a b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundTargetsV2
