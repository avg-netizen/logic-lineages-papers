module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints CoveredEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)

/-- The positive installed filtered report gives the same original
directed-round least graph, keeping its seed and chosen representative. -/
def FilteredLeastProjection : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty seed selected : OTerm α),
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc selected) ![ctx,ty,seed]) →
    D B Γ (leastOnGraph C (recursiveTypedMemo Base) s ctx ty seed selected)

/-- The same packed context and seed cover are read from the positive
joined windows at the endpoints of an actual physical exchange. -/
def JoinedWindowCoveredEndpoints : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (E : Program 4),
    WindowEndpoints (joinedAuxiliaryWindow s base T V TV baseM) E →
    CoveredEndpoints (measuredStrictCover V TV baseM) s E

/-- The original filtered least selector has the same output across
an actual recursive memo exchange, including its original guard checks. -/
def FilteredLeastPreserves : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings),
    CoveredEndpoints C s (recursiveTypedMemo Base) →
    Preserves (recursiveTypedMemo Base) (packedLeastOn C (recursiveTypedMemo Base) s) →
    MemoSelectedReports C s Base →
    Preserves (recursiveTypedMemo Base) (memoFilteredLeast C Base s)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastTargetsV1

