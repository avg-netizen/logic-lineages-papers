module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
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
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsTargetsV1

attribute [local irreducible] programGraph

theorem exact_MatrixEarlierParts : MatrixEarlierParts := by
  intro R depthProgram rawProgram B α Γ prior old input depth raw term args tape table lower
    onDepth onRaw child
  let rowProgram := matrixChildRow depthProgram rawProgram
  have row := (exact_MatrixEarlierLookup R depthProgram rawProgram B α Γ prior old input depth raw
    (rawCons term args) table lower onDepth onRaw).mpr child
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) term args
  exact ⟨unaryGraph cellHead rowProgram term (rawCons term args) tape
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ row,
    unaryGraph cellTail rowProgram args (rawCons term args) tape
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩ row⟩

theorem exact_MatrixArgsAtEmptyTape : MatrixArgsAtEmptyTape := by
  intro B α Γ prior old input depth atKey
  let tape : Fin 4 → OTerm α := ![prior,old,input,z]
  have raw := (exact_MatrixStageKeys B α Γ prior old input depth z atKey).2
  have noCell := unaryGraph cellGood matrixRaw z z tape nilReject raw
  let whenCell := consOf (matrixChildTerm matrixDepth (unaryAfter cellHead matrixRaw))
    (matrixChildArgs matrixDepth (unaryAfter cellTail matrixRaw))
  exact zeroBranchIntro (unaryAfter cellGood matrixRaw) (constantZero 4) whenCell z tape
    noCell (zeroConstantValue tape)

theorem exact_MatrixArgsAtConsTape : MatrixArgsAtConsTape := by
  intro bound B α Γ prior old input depth head tail headTerm headArgs tailTerm tailArgs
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
  have h := (exact_MatrixEarlierParts R matrixDepth headOnTape B α Γ prior old input depth head
    headTerm headArgs table hEarlier d hRead headRow).1
  have t := (exact_MatrixEarlierParts R matrixDepth tailOnTape B α Γ prior old input depth tail
    tailTerm tailArgs table tEarlier d tRead tailRow).2
  let whenCell := consOf (matrixChildTerm matrixDepth headOnTape) (matrixChildArgs matrixDepth tailOnTape)
  have copied : D B Γ (programGraph whenCell (rawCons headTerm tailArgs) tape) :=
    consOfGraph (matrixChildTerm matrixDepth headOnTape) (matrixChildArgs matrixDepth tailOnTape)
      headTerm tailArgs tape h t
  exact successorBranchIntro (unaryAfter cellGood matrixRaw) (constantZero 4) whenCell
    (rawCons headTerm tailArgs) z tape yes copied

#print axioms exact_MatrixEarlierParts
#print axioms exact_MatrixArgsAtEmptyTape
#print axioms exact_MatrixArgsAtConsTape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsProofV1
