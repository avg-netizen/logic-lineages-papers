module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)

def focusAnnotation (Ann field : Program 1) : Program 3 :=
  .composition Ann ![.composition field ![focusChecked] ]

def focusTypeGuard (Ann : Program 1) : Program 3 :=
  .composition equalityTest ![focusAnnotation Ann cellHead,focusAnnotation Ann cellTail]

/-- The exact original focused pair is returned after its actual two
annotation computations report the same type. -/
def typedFocus (Ann : Program 1) : Program 3 :=
  branch (focusTypeGuard Ann) (constantZero 3) focusChecked

def OpenTypedFocusErase : Prop :=
  ∀ (Ann : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (n : OTerm α),
    D B Γ (programGraph (typedFocus Ann) (suc n) xs) →
    D B Γ (programGraph focusChecked (suc n) xs)

def OpenTypedFocusPair : Prop :=
  ∀ (Ann : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (a b τa τb : OTerm α),
    D B Γ (unary Ann τa a) → D B Γ (unary Ann τb b) →
    ((D B Γ (programGraph focusChecked (rawCons a b) xs) ∧ D B Γ (eqn τa τb)) ↔
      D B Γ (programGraph (typedFocus Ann) (rawCons a b) xs))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
