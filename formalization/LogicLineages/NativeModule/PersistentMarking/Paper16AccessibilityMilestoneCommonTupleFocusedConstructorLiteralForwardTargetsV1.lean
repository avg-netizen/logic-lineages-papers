module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorOwnForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

/-! Literal constructor context introduction. A real focus report on the
actual changed list and a real child run supply the parent source run. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorOwnForwardTargetsV1 (focusedConstructorFallback)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)

def OpenFocusedOrdinaryContextOwnForward : Prop :=
  ∀ (focus P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head left right position a child b k : OTerm α),
    D B Γ (programGraph focus (rawCons a b) ![position,left,right]) →
    D B Γ (programGraph (ownRun P (focusedConstructorFallback focus)) (suc k) ![a,child,b]) →
    D B Γ (programGraph (ownRun P (focusedConstructorFallback focus)) (suc k)
      ![namedTerm 4 head left,contextWitness 2 position child,namedTerm 4 head right])

def OpenFocusedNumberedBaseContextOwnForward : Prop :=
  ∀ (focus P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head ty stamp fixed left right position a child b k : OTerm α),
    D B Γ (programGraph focus (rawCons a b) ![position,left,right]) →
    D B Γ (programGraph (ownRun P (focusedConstructorFallback focus)) (suc k) ![a,child,b]) →
    D B Γ (programGraph (ownRun P (focusedConstructorFallback focus)) (suc k)
      ![numberedTerm head ty stamp left fixed,contextWitness 3 position child,numberedTerm head ty stamp right fixed])

def OpenFocusedNumberedExtraContextOwnForward : Prop :=
  ∀ (focus P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head ty stamp fixed left right position a child b k : OTerm α),
    D B Γ (programGraph focus (rawCons a b) ![position,left,right]) →
    D B Γ (programGraph (ownRun P (focusedConstructorFallback focus)) (suc k) ![a,child,b]) →
    D B Γ (programGraph (ownRun P (focusedConstructorFallback focus)) (suc k)
      ![numberedTerm head ty stamp fixed left,contextWitness 4 position child,numberedTerm head ty stamp fixed right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardTargetsV1
