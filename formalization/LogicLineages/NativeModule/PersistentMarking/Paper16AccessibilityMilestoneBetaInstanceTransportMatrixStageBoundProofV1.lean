module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
  (exact_OpenBoundRead exact_OpenLiteralOtherTag)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixStageKeys)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1 (exact_MatrixTermFromStage)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atTape (bound : Program 3)
    (prior old input depth ty index value : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm depth (namedTerm 1 ty index))))
    (ran : D B Γ (programGraph bound (suc value) ![input,depth,namedTerm 1 ty index])) :
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) value ![prior,old,input,z]) := by
  let raw := namedTerm 1 ty index
  let xs : Fin 4 → OTerm α := ![prior,old,input,z]
  let P : Program 4 := .composition bound ![.projection 2,matrixDepth,matrixRaw]
  obtain ⟨d,r⟩ := exact_MatrixStageKeys B α Γ prior old input depth raw key
  have inner : D B Γ (programGraph P (suc value) xs) := by
    apply compositionValue bound ![.projection 2,matrixDepth,matrixRaw]
      (suc value) xs ![input,depth,raw] ran
    intro i
    exact Fin.cases (projectionValue 2 xs) (Fin.cases d (Fin.cases r (fun j => Fin.elim0 j))) i
  have built : D B Γ (programGraph (matrixBound bound) value xs) :=
    unaryGraph predecessor P value (suc value) xs (predecessorSuccessor value) inner
  have noFree : D B Γ (programGraph (matrixTermProbe 0 2) z xs) :=
    unaryGraph (nodeGood (literal 1 0) 2) matrixRaw z raw xs
      (exact_OpenLiteralOtherTag 0 1 2 [ty,index] (by decide)) r
  have takeBound : D B Γ (programGraph (matrixTermProbe 1 2) (suc z) xs) :=
    unaryGraph (nodeGood (literal 1 1) 2) matrixRaw (suc z) raw xs (exact_OpenBoundRead ty index).1 r
  let tail : List (Nat × Nat × Program 4) :=
    [(2,2,matrixLambda),(3,1,matrixRaw),(4,2,matrixOrdinary),(5,5,matrixNumbered),(6,4,matrixAuxiliary)]
  have active : D B Γ (programGraph (matrixRoute ((1,2,matrixBound bound)::tail)) value xs) :=
    successorBranchIntro (matrixTermProbe 1 2) (matrixRoute tail) (matrixBound bound)
      value z xs takeBound built
  exact zeroBranchIntro (matrixTermProbe 0 2) (matrixRoute ((1,2,matrixBound bound)::tail))
    matrixRaw value xs noFree active

theorem exact_MatrixValueAtBound : MatrixValueAtBound := by
  intro bound B α Γ input depth ty index value raw callback
  have rawPositive : D B Γ (ltF z raw) :=
    zeroBelowSuccessor (pairTerm (numeral 1) (rawCons ty (rawCons index z)))
  have rank : D B Γ (ltF z (pairTerm depth raw)) :=
    strictWeakTrans z raw (pairTerm depth raw) rawPositive (exact_OpenRawConsBounds B α Γ depth raw).2
  apply exact_MatrixTermFromStage bound B α Γ input depth raw value rank
  intro β j Δ prior old keep key table
  simp only [raw,namedRename] at key
  have original := renameInto callback j Δ keep
  simp only [raw,programRename,tripleInputsRename,sucRelabel,namedRename] at original
  exact atTape bound prior old (input.relabel j) (depth.relabel j) (ty.relabel j)
    (index.relabel j) (value.relabel j) key original

#print axioms exact_MatrixValueAtBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
