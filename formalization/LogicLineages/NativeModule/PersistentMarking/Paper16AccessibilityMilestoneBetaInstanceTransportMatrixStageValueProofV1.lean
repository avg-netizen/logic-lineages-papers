module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
  (exact_MatrixPreviousTable exact_MatrixAssembleRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
  (exact_MatrixValueFromRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
  (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixArgumentFromRow (bound : Program 3)
    (input depth raw term args : OTerm α)
    (selected : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound))
      (rawCons term args) ![input,depth,raw])) :
    D B Γ (programGraph (matrixArgumentValue bound) args ![input,depth,raw]) := by
  obtain ⟨found⟩ := canonicalCell (body := B) (Γ := Γ) term args
  apply compositionValue cellTail (fun _ : Fin 1 => selectedContextMemo (singletonMatrixStage bound))
    args ![input,depth,raw] ![rawCons term args]
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight found)⟩
  intro i
  obtain rfl := Fin.eq_zero i
  exact selected

theorem exact_MatrixTermFromStage : MatrixTermFromStage := by
  intro bound B α Γ input depth raw result R positive produce
  let goal := programGraph (singletonMatrixValue bound) (suc result) ![input,depth,raw]
  apply exact_MatrixPreviousTable R B α Γ input depth raw z goal positive
  intro β j Δ prior old keep key table
  have term := produce β j Δ prior old keep key table
  apply programCases matrixArgs ![prior,old,input.relabel j,z] (goal.relabel j)
  intro γ k Θ args inherit argsAt
  simp only [quadInputsRename,zRelabel] at argsAt
  have key' := renameInto key k Θ inherit
  simp only [eqnRelabel,sucRelabel,typedPairRename] at key'
  have table' := renameInto table k Θ inherit
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at table'
  have term' := renameInto term k Θ inherit
  simp only [programRename,quadInputsRename,zRelabel] at term'
  let a := (input.relabel j).relabel k
  let d := (depth.relabel j).relabel k
  let q := (raw.relabel j).relabel k
  let t := (result.relabel j).relabel k
  have complete := exact_MatrixAssembleRow bound B γ Θ a d q
    (prior.relabel k) (old.relabel k) t args key' table' term' argsAt
  simpa only [goal,programRename,tripleInputsRename,sucRelabel] using
    exact_MatrixValueFromRow bound B γ Θ a d q t args complete

theorem exact_MatrixArgumentsFromStage : MatrixArgumentsFromStage := by
  intro bound B α Γ input depth raw result R positive produce
  let goal := programGraph (matrixArgumentValue bound) result ![input,depth,raw]
  apply exact_MatrixPreviousTable R B α Γ input depth raw z goal positive
  intro β j Δ prior old keep key table
  have args := produce β j Δ prior old keep key table
  apply programCases (matrixRoute (matrixTermCases bound)) ![prior,old,input.relabel j,z] (goal.relabel j)
  intro γ k Θ term inherit termAt
  simp only [quadInputsRename,zRelabel] at termAt
  have key' := renameInto key k Θ inherit
  simp only [eqnRelabel,sucRelabel,typedPairRename] at key'
  have table' := renameInto table k Θ inherit
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at table'
  have args' := renameInto args k Θ inherit
  simp only [programRename,quadInputsRename,zRelabel] at args'
  let a := (input.relabel j).relabel k
  let d := (depth.relabel j).relabel k
  let q := (raw.relabel j).relabel k
  let t := (result.relabel j).relabel k
  have complete := exact_MatrixAssembleRow bound B γ Θ a d q
    (prior.relabel k) (old.relabel k) term t key' table' termAt args'
  simpa only [goal,programRename,tripleInputsRename] using
    exact_MatrixArgumentFromRow bound a d q term t complete

#print axioms exact_MatrixArgumentFromRow
#print axioms exact_MatrixTermFromStage
#print axioms exact_MatrixArgumentsFromStage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
