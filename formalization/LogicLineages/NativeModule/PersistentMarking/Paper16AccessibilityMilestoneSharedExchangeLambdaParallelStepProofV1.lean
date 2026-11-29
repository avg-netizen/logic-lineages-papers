module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target SHA-256 `cd69f4a65819a570d9a79471c9aa94f2124464f8ed9f627b0dce4555feaaddb5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel zRelabel)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneCommonTupleLambdaWindowProofV1 (exact_OpenLexicalLambdaBodyWindow)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
  (exact_PreviousTypedParallelLeast typedParallelBelowRename)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelLeastProofV1 (exact_OpenJoinedLambdaSharedLeast)
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageGraphRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2 (exact_JoinedWindowMinimum)

attribute [local irreducible] programGraph

private theorem positiveRename {α β : Type} (L : Program 3) (c t q m : OTerm α) (j : α → β) :
    (programGraph L (suc m) ![c,t,q]).relabel j =
      programGraph L (suc (m.relabel j)) ![c.relabel j,t.relabel j,q.relabel j] := by
  change (observe L c t q (suc m)).relabel j = _
  rw [observeRename,sucRelabel]
  rfl

set_option maxHeartbeats 1000000 in
theorem exact_OpenJoinedParallelLambdaStep : OpenJoinedParallelLambdaStep := by
  intro rawRefinement S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx dom cod a b selected before leftQ rightQ relation source
  let Raw := imageExchange Pex true
  have childA := exact_OpenLexicalLambdaBodyWindow S K F Decl DA R TV HV fallback decl headers
    B α Γ ctx dom cod a leftQ
  have childB := exact_OpenLexicalLambdaBodyWindow S K F Decl DA R TV HV fallback decl headers
    B α Γ ctx dom cod b rightQ
  have existsA := exact_JoinedWindowMinimum s base Tg V TV baseM E B α Γ (rawCons dom ctx) cod a childA
  apply casesLeastOn C E s (rawCons dom ctx) cod a _ existsA
  intro β j Δ a0 keep aMin
  rw [rawConsRename] at aMin
  let c := ctx.relabel j
  let d := dom.relabel j
  let t := cod.relabel j
  let x := a.relabel j
  let y := b.relabel j
  let m := selected.relabel j
  let parent := pairTerm (lambdaTerm d x) (lambdaTerm d y)
  have previous := renameInto before j Δ keep
  simp only [typedParallelBelowRename,typedPairRename,lambdaRename] at previous
  have qx := renameInto childA j Δ keep
  have qy := renameInto childB j Δ keep
  simp only [windowRename,rawConsRename] at qx qy
  have edge := renameInto relation j Δ keep
  simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at edge
  have rank : Nonempty (Derivation B Δ (ltF (pairTerm x y) parent)) :=
    exact_OpenSparsePairStrict B β Δ x y (lambdaTerm d x) (lambdaTerm d y)
      (exact_CancellationFieldRank (B := B) (Γ := Δ) 2 x [d,x] (by simp))
      (exact_CancellationFieldRank (B := B) (Γ := Δ) 2 y [d,y] (by simp))
  have reports := (exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback).2.2.2
  have canonicalA : G B Δ L (suc a0) ![rawCons d c,t,x] := reports B β Δ (rawCons d c) t x a0 aMin
  have canonicalB := exact_PreviousTypedParallelLeast Q L Raw B β Δ parent (rawCons d c) t x y a0
    rank previous qx qy edge canonicalA
  have bMin := exact_FilteredLeastProjection C Base s B β Δ (rawCons d c) t y a0 canonicalB
  have oldLeft := renameInto leftQ j Δ keep
  have oldRight := renameInto rightQ j Δ keep
  simp only [windowRename,rawConsRename,lambdaRename] at oldLeft oldRight
  have oldSource := renameInto source j Δ keep
  simp only [positiveRename,rawConsRename,lambdaRename] at oldSource
  have out := exact_OpenJoinedLambdaSharedLeast rawRefinement S K F Decl DA R TV HV fallback decl headers
    B β Δ c d t x y a0 m oldLeft oldRight aMin bMin oldSource
  simp only [positiveRename,rawConsRename,lambdaRename]
  exact out

#print axioms exact_OpenJoinedParallelLambdaStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelStepProofV1
