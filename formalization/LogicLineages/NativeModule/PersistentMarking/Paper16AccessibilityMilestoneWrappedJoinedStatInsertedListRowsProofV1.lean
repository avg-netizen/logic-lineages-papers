module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedScanOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTargetMapLocalIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectWitnessEnvelopeOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

/-! Frozen target 2a871afb. Literal nil, absent-slot and present-slot
rows for the original insertion scan/projection and its actual cap. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue zeroValue outputTransport equalEqn programRename emptyRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalRawListRecursionSyntaxProof (recRename)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename consTermRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalDirectInsertedIntroProof (exact_OriginalInsertedRowIntro exact_OriginalScanConsIntro)
open NumberedWindowInternalDirectInsertedRowTargets (oneTerm)
open NumberedWindowInternalDirectInsertedScan (exactOpenScanNil)
open NumberedWindowInternalDirectInsertedScanTargets (loopAccept)
open NumberedWindowInternalDirectInsertedTargetsMapTargets (scratchTargets targetBase targetStep)
open NumberedWindowInternalDirectTargetMapLocalIntroProof
  (exact_OpenTargetProjectionNil exact_OpenTargetProjectionStepIntro)
open NumberedWindowInternalDirectWitnessEnvelope (exactOpenTriple)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (reports tripleTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1 (exact_OpenStatRepeatZero exact_OpenStatRepeatStep)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem tapeTwo (a b : OTerm α) :
    (![a,b] : Fin 2 → OTerm α) = Fin.cons a (Fin.cons b Fin.elim0) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem moveData {β : Type} (path : Program 3) (a m r H rows raw count bound : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (held : D B Γ (StatInsertListData path a m r H rows raw count bound)) :
    D B Δ (StatInsertListData path (a.relabel j) (m.relabel j) (r.relabel j) (H.relabel j)
      (rows.relabel j) (raw.relabel j) (count.relabel j) (bound.relabel j)) := by
  have got := renameInto held j Δ keep
  simpa only [StatInsertListData,conjunctionRename,repackGraph,loopAccept,recRename,unaryRename,
    inputsRename,programRename,consTermRename,emptyRename,binaryInputsRename,orderRename,sucRelabel,zRelabel,oneTerm,NumberedWindowInternalDirectInsertedRowTargets.Zero] using got

private theorem lengthNext (out head tail count : OTerm α)
    (cell : D B Γ (consGraph out head tail)) (prior : D B Γ (unary poolLength count tail)) :
    D B Γ (unary poolLength (suc count) out) := by
  let step : Program 2 := .composition .succ (fun _ : Fin 1 => .projection 1)
  have plus : D B Γ (programGraph step (suc count) ![head,count]) := by
    apply compositionValue .succ (fun _ : Fin 1 => .projection 1)
      (suc count) ![head,count] ![count] (successorValue ![count])
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 ![head,count]
  exact consValue (constantZero 0) step out head tail count (suc count) Fin.elim0 cell prior
    (by simpa only [tapeTwo] using plus)

theorem nilData (path : Program 3) (mapped removed H : OTerm α)
    (zero : D B Γ (eqn mapped z)) :
    D B Γ (StatInsertListData path z mapped removed H z z z z) := by
  have retaped : D B Γ (unary scratchTargets (suc mapped) z) :=
    outputTransport scratchTargets (suc z) (suc mapped) ![z] (zero.map (fun e => congSuc (symm e)))
      (exact_OpenTargetProjectionNil B α Γ)
  have packed : D B Γ (repackGraph z z) := nilValue .zero fieldCons z Fin.elim0 (zeroValue Fin.elim0)
  have length : D B Γ (unary poolLength z z) :=
    nilValue (constantZero 0) (.composition .succ (fun _ : Fin 1 => .projection (1 : Fin 2)))
      z Fin.elim0 (constantZeroValue Fin.elim0)
  exact andI packed (andI (exactOpenScanNil path B α Γ removed)
    (andI retaped (andI length (andI (exact_OpenStatRepeatZero B α Γ H) ⟨equalToNext (refl z)⟩))))

theorem skipData (path : Program 3) (current seed tail mapped next removed H rows raw count bound : OTerm α)
    (cell : D B Γ (consGraph current seed tail))
    (same : D B Γ (eqn mapped next))
    (known : D B Γ (StatInsertListData path tail next removed H rows raw count bound)) :
    D B Γ (StatInsertListData path current mapped removed H rows raw (suc count) (rawCons H bound)) := by
  have packed := andL known
  have accepted := andL (andR known)
  have projection := andL (andR (andR known))
  have length := andL (andR (andR (andR known)))
  have majorant := andL (andR (andR (andR (andR known))))
  have below := andR (andR (andR (andR (andR known))))
  have kept := outputTransport scratchTargets (suc next) (suc mapped) ![rows]
    (same.map (fun e => congSuc (symm e))) projection
  have grow := (exact_OpenRawConsBounds B α Γ H bound).2
  have code := rightSuccessor raw (rawCons H bound) (weakStrictTrans raw bound (rawCons H bound) below grow)
  exact andI packed (andI accepted (andI kept (andI (lengthNext current seed tail count cell length)
    (andI (exact_OpenStatRepeatStep B α Γ count H bound majorant) code))))

theorem consData (path : Program 3)
    (current seed tail mapped next removed removedKeys H rows raw count bound newRows target dom cert : OTerm α)
    (cell : D B Γ (consGraph current seed tail))
    (nextCell : D B Γ (consGraph mapped target next))
    (rowCell : D B Γ (consGraph newRows (tripleTerm 4 target dom cert) rows))
    (pool : D B Γ (unary parser (suc removedKeys) removed))
    (domMember : D B Γ (memberGraph removedKeys dom))
    (edge : D B Γ (accepts path dom cert target))
    (headBound : D B Γ (ltF (tripleTerm 4 target dom cert) (suc H)))
    (known : D B Γ (StatInsertListData path tail next removed H rows raw count bound)) :
    D B Γ (StatInsertListData path current mapped removed H newRows (rawCons (tripleTerm 4 target dom cert) raw)
      (suc count) (rawCons H bound)) := by
  let row := tripleTerm 4 target dom cert
  have packed := andL known
  have accepted := andL (andR known)
  have projection := andL (andR (andR known))
  have length := andL (andR (andR (andR known)))
  have majorant := andL (andR (andR (andR (andR known))))
  have below := andR (andR (andR (andR (andR known))))
  have checkedRow := exact_OriginalInsertedRowIntro path removed removedKeys target dom cert pool domMember
    (by rwa [← acceptsGraph])
  have newScan := exact_OriginalScanConsIntro path newRows row rows removed rowCell checkedRow accepted
  obtain ⟨introduce⟩ := exactOpenTriple B α Γ 4 row target dom cert
  have packMatch : D B Γ (equal row (tripleTerm 4 target dom cert)) := by
    rw [equalEqn]
    exact ⟨refl row⟩
  obtain ⟨matching⟩ := packMatch
  have read := Derivation.implicationElimination (Derivation.conjunctionLeft introduce) matching
  have grow := exact_OpenTargetProjectionStepIntro B α Γ row target next mapped
    ⟨Derivation.conjunctionLeft read⟩ ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight read)⟩ nextCell
  have newProjection : D B Γ (unary scratchTargets (suc mapped) newRows) :=
    consValue targetBase targetStep newRows row rows (suc next) (suc mapped) Fin.elim0 rowCell projection
      (by simpa only [tapeTwo] using grow)
  have newPacked : D B Γ (repackGraph (rawCons row raw) newRows) :=
    consValue .zero fieldCons newRows row rows raw (rawCons row raw) Fin.elim0 rowCell packed
      (NumberedWindowInternalSparsePairGraphProof.consGraph row raw)
  have newLength := lengthNext current seed tail count cell length
  have newMajorant := exact_OpenStatRepeatStep B α Γ count H bound majorant
  have newBound := exact_OpenSparseConsWeak B α Γ row H raw bound headBound below
  exact andI newPacked (andI newScan (andI newProjection (andI newLength (andI newMajorant newBound))))

#print axioms nilData
#print axioms skipData
#print axioms consData

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1
