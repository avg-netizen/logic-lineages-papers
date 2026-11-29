module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoUnfoldingProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)

/-- The particular checked joined exchange keeps the original scratch cover,
including under its installed recursive typed memo. -/
def JoinedMemoKeepsCover : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1),
    KeepsCover (measuredStrictCover V TV baseM) s
      (recursiveTypedMemo (joinedBiAuxBase s X base T V TV baseM))

/-- If two raw seeds have the same selected least, each lies in the actual
scratch cover computed at the other seed. The members and least reports
are original physical graphs. -/
def SameLeastPoolMember : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings), KeepsCover C s E →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty first second selected scratch : OTerm α),
    D B Γ (leastOnGraph C E s ctx ty first selected) →
    D B Γ (leastOnGraph C E s ctx ty second selected) →
    D B Γ (unary (scratchVertices C s) scratch first) →
    D B Γ (memberGraph scratch second)

/-- A positive window of the selected representative also pays the
window at its raw seed. Original round transport and functionality
determine the output of the very same window on that seed. -/
def SeedWindowFromSelected : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (W : Program 3), WindowEndpoints W E →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty seed selected : OTerm α),
    D B Γ (leastOnGraph C E s ctx ty seed selected) →
    D B Γ (observe W ctx ty selected (suc z)) →
    D B Γ (observe W ctx ty seed (suc z))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolTargetsV1

