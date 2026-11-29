module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchCoverageTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def OpenScratchCoverage : Prop :=
  ∀ (C : Program 3) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx raw contents vertices : OTerm α),
    D B Γ (unary parser (suc contents) ctx) →
    D B Γ (unary (scratchVertices C s) vertices raw) →
    D B Γ (memberGraph vertices raw) →
    D B Γ (coverageReport C s ctx raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchCoverageTargetsV2
