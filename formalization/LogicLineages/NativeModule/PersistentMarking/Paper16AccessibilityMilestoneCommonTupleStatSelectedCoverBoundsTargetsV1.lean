module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEdgeOnCoverProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPackedLeastOnProof

/-! Covers at genuine selected representatives bound the original raw seeds.
Preservation is along the real edge program used by the original least. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def OpenSelectedCoverReport : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings), KeepsCover C s E →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty seed selected cover : OTerm α),
      D B Γ (leastOnGraph C E s ctx ty seed selected) →
      D B Γ (unary (scratchVertices C s) cover seed) →
      D B Γ (unary (scratchVertices C s) cover selected)

def OpenSelectedCoverSeedBound : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings), KeepsCover C s E →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty seed selected cover : OTerm α),
      D B Γ (leastOnGraph C E s ctx ty seed selected) →
      D B Γ (unary (scratchVertices C s) cover selected) → D B Γ (ltF seed cover)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsTargetsV1
