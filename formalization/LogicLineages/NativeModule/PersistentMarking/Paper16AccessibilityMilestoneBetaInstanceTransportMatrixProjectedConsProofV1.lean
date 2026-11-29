module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight strictWeakTrans)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermProofV1 (exact_MatrixEarlierTermValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1 (exact_MatrixArgumentsFromStage)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEarlierArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsTargetsV1

attribute [local irreducible] programGraph

theorem exact_MatrixProjectedConsTape : MatrixProjectedConsTape := by
  intro bound B α Γ prior old input depth head tail headTerm tailArgs
    R atKey table headRow tailRow
  let tape : Fin 4 → OTerm α := ![prior,old,input,z]
  let raw := rawCons head tail
  let headOnTape := unaryAfter cellHead matrixRaw
  let tailOnTape := unaryAfter cellTail matrixRaw
  obtain ⟨d,r⟩ := exact_MatrixStageKeys B α Γ prior old input depth raw atKey
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) head tail
  have hRead : D B Γ (programGraph headOnTape head tape) :=
    unaryGraph cellHead matrixRaw head raw tape ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ r
  have tRead : D B Γ (programGraph tailOnTape tail tape) :=
    unaryGraph cellTail matrixRaw tail raw tape ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩ r
  have yes : D B Γ (programGraph (unaryAfter cellGood matrixRaw) (suc z) tape) :=
    unaryGraph cellGood matrixRaw (suc z) raw tape ⟨Derivation.conjunctionLeft cell⟩ r
  obtain ⟨shortHead,shortTail⟩ := exact_OpenRawConsBounds B α Γ head tail
  obtain ⟨hOrder⟩ := (exact_OpenSingletonMatrixRank B α Γ).1 depth head raw shortHead
  obtain ⟨tOrder⟩ := (exact_OpenSingletonMatrixRank B α Γ).1 depth tail raw shortTail
  obtain ⟨key⟩ := atKey
  have hEarlier : D B Γ (ltF (pairTerm depth head) (suc prior)) :=
    ⟨orderRight (pairTerm depth head) (symm key) hOrder⟩
  have tEarlier : D B Γ (ltF (pairTerm depth tail) (suc prior)) :=
    ⟨orderRight (pairTerm depth tail) (symm key) tOrder⟩
  have h := exact_MatrixEarlierTermValue bound matrixDepth headOnTape B α Γ prior old input depth
    head headTerm table hEarlier d hRead headRow
  have t := exact_MatrixEarlierArgumentValue bound matrixDepth tailOnTape B α Γ prior old input depth
    tail tailArgs table tEarlier d tRead tailRow
  let whenCell := consOf (matrixChildTerm matrixDepth headOnTape) (matrixChildArgs matrixDepth tailOnTape)
  have copied : D B Γ (programGraph whenCell (rawCons headTerm tailArgs) tape) :=
    consOfGraph (matrixChildTerm matrixDepth headOnTape) (matrixChildArgs matrixDepth tailOnTape)
      headTerm tailArgs tape h t
  exact successorBranchIntro (unaryAfter cellGood matrixRaw) (constantZero 4) whenCell
    (rawCons headTerm tailArgs) z tape yes copied

theorem exact_MatrixProjectedCons : MatrixProjectedCons := by
  intro bound B α Γ input depth head tail headResult tailResult hval tval
  let raw := rawCons head tail
  have pos : D B Γ (ltF z raw) := zeroBelowSuccessor (pairTerm head tail)
  have rank : D B Γ (ltF z (pairTerm depth raw)) :=
    strictWeakTrans z raw (pairTerm depth raw) pos (exact_OpenRawConsBounds B α Γ depth raw).2
  apply exact_MatrixArgumentsFromStage bound B α Γ input depth raw (rawCons headResult tailResult) rank
  intro β j Δ prior old keep key table
  have h := renameInto hval j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at h
  have t := renameInto tval j Δ keep
  simp only [programRename,tripleInputsRename] at t
  simp only [raw,rawConsRename] at key
  simp only [rawConsRename]
  exact exact_MatrixProjectedConsTape bound B β Δ prior old (input.relabel j)
    (depth.relabel j) (head.relabel j) (tail.relabel j) (headResult.relabel j) (tailResult.relabel j)
    key table h t

#print axioms exact_MatrixProjectedConsTape
#print axioms exact_MatrixProjectedCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
