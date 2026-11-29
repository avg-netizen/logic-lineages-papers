module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2

/-! Pay the actual selected-member guards of the installed typed focus.
The actual image annotations remain explicit object reports. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def OpenFocusCheckedIntro : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (position left right ls rs a b : OTerm α),
    D B Γ (parserGraph (suc ls) left) → D B Γ (parserGraph (suc rs) right) →
    D B Γ (memberGraph ls a) → D B Γ (memberGraph rs b) →
    D B Γ (programGraph contextFocus (rawCons a b) ![position,left,right]) →
    D B Γ (programGraph focusChecked (rawCons a b) ![position,left,right])
def OpenTypedMatrixFocusNatural : Prop :=
  ∀ (bound : Program 3) (Ann : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth position left right ls rs a b mappedLeft mappedRight ms mt ma mb ty : OTerm α),
    D B Γ (parserGraph (suc ls) left) → D B Γ (parserGraph (suc rs) right) →
    D B Γ (parserGraph (suc ms) mappedLeft) → D B Γ (parserGraph (suc mt) mappedRight) →
    D B Γ (programGraph (typedFocus Ann) (rawCons a b) ![position,left,right]) →
    D B Γ (programGraph (matrixArgumentValue bound) mappedLeft ![input,depth,left]) →
    D B Γ (programGraph (matrixArgumentValue bound) mappedRight ![input,depth,right]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b]) →
    D B Γ (unary Ann ty ma) → D B Γ (unary Ann ty mb) →
    D B Γ (programGraph (typedFocus Ann) (rawCons ma mb) ![position,mappedLeft,mappedRight])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
