module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedRoundsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Introduction for the original physical Stat Mark-pair scan.  The final
statement uses the source raw code itself as the original peel fuel. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalAdditionLawsProof (add)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelStateStep statPeelIterate)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)

def OpenStatPeelMatchedIntro : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binder a b start next : OTerm α),
    D B Γ (consGraph start (rawLambdaTerm binder a) (rawLambdaTerm binder b)) →
    D B Γ (consGraph next a b) →
    D B Γ (unary statPeelStateStep next start)

def OpenStatPeelTerminalFixed : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b stop fuel : OTerm α),
    D B Γ (statTerminalPair Decl a b) → D B Γ (consGraph stop a b) →
    D B Γ (programGraph statPeelIterate stop ![fuel,stop])

def OpenStatPeelPrefixRunExtra : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders q r a b count extra start stop : OTerm α),
    D B Γ (statLambdaWrapGraph q binders a) →
    D B Γ (statLambdaWrapGraph r binders b) →
    D B Γ (unary poolLength count binders) →
    D B Γ (statTerminalPair Decl a b) →
    D B Γ (consGraph start q r) → D B Γ (consGraph stop a b) →
    D B Γ (programGraph statPeelIterate stop ![add count extra,start])

def OpenStatMarkPairFromPrefix : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders q r a b : OTerm α),
    D B Γ (statLambdaWrapGraph q binders a) →
    D B Γ (statLambdaWrapGraph r binders b) →
    D B Γ (statTerminalPair Decl a b) →
    D B Γ (Accepted (statMarkPair Decl) q r)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
