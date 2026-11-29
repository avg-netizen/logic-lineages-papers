module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans congSuc cancelSuc)
open ID1Completion.InternalAdditionLawsProof (add congAddLeft)
open ID1Completion.InternalMultiplicationLawsProof (congAddRight)
open ID1Completion.InternalSquareRootArithmetic (square)
open ID1Completion.InternalSquareRootArithmeticSupportProof (squareCongr strictWeakTrans)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixValueFromRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixRowsAtPositiveKey)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

def exact_MatrixRawConsCongruence {h h' tail tail' : OTerm α}
    (head : Derivation B Γ (eqn h h')) (rest : Derivation B Γ (eqn tail tail')) :
    Derivation B Γ (eqn (rawCons h tail) (rawCons h' tail')) :=
  congSuc (trans
    (congAddRight h (squareCongr (trans (congAddRight tail head) (congAddLeft h' rest))))
    (congAddLeft (square (add h' tail')) head))

theorem exact_MatrixSuccessorKeyPositive (depth raw : OTerm α) :
    D B Γ (ltF z (pairTerm (suc depth) raw)) :=
  strictWeakTrans z (suc depth) (pairTerm (suc depth) raw) (zeroBelowSuccessor depth)
    (exact_OpenRawConsBounds B α Γ (suc depth) raw).1

theorem exact_MatrixTermRowAtPositiveKey : MatrixTermRowAtPositiveKey := by
  intro bound B α Γ input depth raw value goal rank observed use
  apply exact_MatrixRowsAtPositiveKey bound B α Γ input depth raw z goal rank
  intro β j Δ term args keep rawRow
  let a := input.relabel j
  let d := depth.relabel j
  let q := raw.relabel j
  let v := value.relabel j
  let R := selectedContextMemo (singletonMatrixStage bound)
  have seen := renameInto observed j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at seen
  have read := exact_MatrixValueFromRow bound B β Δ a d q term args rawRow
  obtain ⟨same⟩ := valueUnique (singletonMatrixValue bound) (suc term) (suc v) ![a,d,q] read seen
  have row := outputTransport R (rawCons term args) (rawCons v args) ![a,d,q]
    ⟨exact_MatrixRawConsCongruence (cancelSuc same) (refl args)⟩ rawRow
  exact use β j Δ args keep row

#print axioms exact_MatrixRawConsCongruence
#print axioms exact_MatrixSuccessorKeyPositive
#print axioms exact_MatrixTermRowAtPositiveKey

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
