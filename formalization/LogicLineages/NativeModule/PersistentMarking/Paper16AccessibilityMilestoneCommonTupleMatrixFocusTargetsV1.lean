module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsTargetsV1

/-! Physical one-hole focus commutes with the actual positive matrix and
its original argument projection. Typed membership/annotation remain later consumers. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def OpenMatrixFocusHere : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth a b tail ma mb mt left right : OTerm α),
    D B Γ (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b]) →
    D B Γ (programGraph (matrixArgumentValue bound) mt ![input,depth,tail]) →
    D B Γ (programGraph (matrixArgumentValue bound) left ![input,depth,rawCons a tail]) →
    D B Γ (programGraph (matrixArgumentValue bound) right ![input,depth,rawCons b tail]) →
    D B Γ (programGraph contextFocus (rawCons ma mb) ![z,left,right])
def OpenMatrixFocusSkip : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head position left right mh ml mr mappedLeft mappedRight out : OTerm α),
    D B Γ (programGraph (singletonMatrixValue bound) (suc mh) ![input,depth,head]) →
    D B Γ (programGraph (matrixArgumentValue bound) ml ![input,depth,left]) →
    D B Γ (programGraph (matrixArgumentValue bound) mr ![input,depth,right]) →
    D B Γ (programGraph (matrixArgumentValue bound) mappedLeft ![input,depth,rawCons head left]) →
    D B Γ (programGraph (matrixArgumentValue bound) mappedRight ![input,depth,rawCons head right]) →
    D B Γ (programGraph contextFocus out ![position,ml,mr]) →
    D B Γ (programGraph contextFocus out ![suc position,mappedLeft,mappedRight])
def OpenMatrixFocusNatural : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth position left right a b mappedLeft mappedRight ma mb : OTerm α),
    D B Γ (programGraph contextFocus (rawCons a b) ![position,left,right]) →
    D B Γ (programGraph (matrixArgumentValue bound) mappedLeft ![input,depth,left]) →
    D B Γ (programGraph (matrixArgumentValue bound) mappedRight ![input,depth,right]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b]) →
    D B Γ (programGraph contextFocus (rawCons ma mb) ![position,mappedLeft,mappedRight])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
