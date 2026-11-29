module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsShiftArgsOneProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixStage)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (shiftArgsOne)
open Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenFAbsShiftArgsOneIntro : OpenFAbsShiftArgsOneIntro := by
  intro B α Γ raw shifted value
  let memo := selectedContextMemo (singletonMatrixStage matrixShiftBound)
  let read : Fin 3 → Program 1 := ![literal 1 1,constantZero 1,.projection 0]
  change D B Γ (programGraph (.composition cellTail (fun _ : Fin 1 => memo)) shifted ![suc z,z,raw]) at value
  apply programCases memo ![suc z,z,raw] (unary shiftArgsOne shifted raw)
  intro β j Δ row keep actual
  rw [unaryRename]
  simp only [tripleInputsRename,sucRelabel,zRelabel] at actual
  let tape : Fin 1 → OTerm β := ![raw.relabel j]
  have tailRun := renameInto value j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at tailRun
  have atRow : D B Δ (unary cellTail (shifted.relabel j) row) := by
    apply compositionRecover cellTail (fun _ : Fin 1 => memo)
      (shifted.relabel j) ![suc z,z,raw.relabel j] ![row] tailRun
    intro i
    obtain rfl := Fin.eq_zero i
    exact actual
  have headRun : D B Δ (programGraph (.composition memo read) row tape) := by
    apply compositionValue memo read row tape ![suc z,z,raw.relabel j] actual
    intro i
    exact Fin.cases (literalGraph 1 tape) (Fin.cases (constantZeroValue tape)
      (Fin.cases (projectionValue 0 tape) (fun n => Fin.elim0 n))) i
  apply compositionValue cellTail (fun _ : Fin 1 => .composition memo read)
    (shifted.relabel j) tape ![row] atRow
  intro i
  obtain rfl := Fin.eq_zero i
  exact headRun

#print axioms exact_OpenFAbsShiftArgsOneIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsShiftArgsOneProofV1
