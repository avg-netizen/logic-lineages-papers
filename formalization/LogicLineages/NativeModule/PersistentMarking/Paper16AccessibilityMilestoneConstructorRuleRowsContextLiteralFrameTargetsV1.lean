module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields fixedSlots)

/-- The three physical tests of a positive constructor-frame fields guard. -/
def OpenLiteralFrameGuards : Prop :=
  ∀ (tag arity : Nat) (kept : List Nat) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (xs : Fin 3 → OTerm α),
    D B Γ (bit (frameFields tag arity kept) xs) →
    D B Γ (bit (onRaw (nodeGood (literal 1 tag) arity) 0) xs) ∧
    D B Γ (bit (onRaw (nodeGood (literal 1 tag) arity) 2) xs) ∧
    D B Γ (bit (fixedSlots kept) xs)

/-- Reading a declared position uses the existing original frame selector at
the same source/witness/target tape. -/
def OpenLiteralFrameSlot : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (i : Fin 3) (values : List (OTerm α)) (n : Nat)
    (bound : n < values.length),
    Reports B Γ (xs i) cellTail values →
    D B Γ (programGraph (frameSlot n i) values[n] xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameTargetsV1
