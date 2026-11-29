module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsTargetsV1

/-! Object graph and code bounds for the actual selected Stat owner cap.
Both real rawLeast/scratchVertices reports remain explicit prerequisites. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)

def OpenStatOwnerCapReport : Prop :=
  ∀ (C : Program 3) (s : Settings) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ya xa yr xr yc xc : OTerm α),
    D B Γ (unary rawLeast yr ya) → D B Γ (unary rawLeast xr xa) →
    D B Γ (unary (scratchVertices C s) yc yr) → D B Γ (unary (scratchVertices C s) xc xr) →
    D B Γ (programGraph (statOwnerCap C s) (add yc xc) ![ya,xa])

def OpenStatCoveredOwnerBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (yc xc key : OTerm α),
    D B Γ (memberGraph yc key ⊔ memberGraph xc key) → D B Γ (ltF key (add yc xc))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenTargetsV1
