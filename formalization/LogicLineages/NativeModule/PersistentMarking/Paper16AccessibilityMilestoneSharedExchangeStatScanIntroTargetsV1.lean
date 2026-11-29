module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialTargetsV1

/-! The positive original Stat scan can be introduced from an actual
removed occurrence and built uniformly over the mapped added list. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1 (MemberChecks)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (someStatRemoved allStatRemoved)

def OpenSomeStatRemovedIntro : Prop :=
  ∀ (p : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (removed owner child : OTerm α),
    D B Γ (memberGraph removed owner) →
    D B Γ (programGraph p (suc z) ![owner,child]) →
    D B Γ (programGraph (someStatRemoved p) (suc z) ![child,removed])

def OpenAllStatRemovedIntro : Prop :=
  ∀ (p : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (added removed : OTerm α),
    MemberChecks (someStatRemoved p) B Γ added removed →
    D B Γ (programGraph (allStatRemoved p) (suc z) ![added,removed])

def OpenStatMatrixScanIntro : Prop :=
  ∀ (Decl : Program 1) (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth added removed mappedAdded mappedRemoved : OTerm α),
    let F := matrixScratchEntry M
    D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![added,removed]) →
    D B Γ (programGraph (scratchMap F) mappedAdded ![added,arg,depth]) →
    D B Γ (programGraph (scratchMap F) mappedRemoved ![removed,arg,depth]) →
    D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![mappedAdded,mappedRemoved])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatScanIntroTargetsV1
