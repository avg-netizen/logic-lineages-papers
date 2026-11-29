module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1

/-! The exact original Stat terminal Mark and arbitrary-decrease Lower
checks persist under the two real physical matrix columns. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

def StatTerminalLiteralIntro : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head stored stamp high base extras : OTerm α),
    (D B Γ (unary Decl stored head) →
      D B Γ (statTerminalPair Decl (markInput head base) (labelOutput head stored stamp base z))) ∧
    (D B Γ (ltF stamp high) →
      D B Γ (statTerminalPair Decl (labelOutput head stored high base extras)
        (labelOutput head stored stamp base extras)))

def OpenStatTerminalMatrix : Prop :=
  ∀ (Decl : Program 1) (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth source target left right : OTerm α),
    D B Γ (statTerminalPair Decl source target) →
    D B Γ (matrixColumnReport true M arg depth source left) →
    D B Γ (matrixColumnReport true M arg depth target right) →
    D B Γ (statTerminalPair Decl left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1
