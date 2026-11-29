module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonShiftHitAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 `4f2c1db803a8213a75cbe64e71649e21ff90bcca51a1fb9a2841e12f84f5653c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans symm addSucc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc sucRelabel z zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof (compareCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralAtomicRawGuardProof (bottomTest)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsOpenProof (exact_OpenShiftHitLiteralsFree)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1 (exact_OpenLexicalShiftNeutralAtZero)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneSharedExchangeFreeBottomTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_EqualMatrixColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem readNonBottom (H : Program 2) (arg depth ty index result image : OTerm α)
    (row : G B Γ (boundInstance H) (suc result) ![arg,depth,boundTerm ty index])
    (actual : D B Γ (matrixColumnReport true (boundInstance H) arg depth (boundTerm ty index) image))
    (off : D B Γ (unary bottomTest z result)) : D B Γ (unary bottomTest z image) := by
  let M := boundInstance H
  let raw := boundTerm ty index
  have same := exact_EqualMatrixColumns true M B α Γ arg depth raw raw result image ⟨refl raw⟩
    (exact_MatrixValueAtBound M B α Γ arg depth ty index result row) actual
  exact exchangeImageUnaryTape bottomTest result image z same off

theorem exact_OpenFreeInsertedBoundNonBottom : OpenFreeInsertedBoundNonBottom := by
  intro F Decl TV HV B α Γ dom name depth ty index image arg inserted actual
  let H := lexicalInstanceShift F Decl TV HV
  let goal := unary bottomTest z image
  apply compareCases index depth goal
  · let before := ltF index depth
    let Δ := before :: Γ
    have held : D B Δ before := ⟨.hypothesis List.mem_cons_self⟩
    exact readNonBottom H arg depth ty index (boundTerm ty index) image
      ((exact_OpenLexicalSingletonRuns H B α Δ arg depth ty index).1 held)
      (withHyp actual before) (exact_OpenLiteralOtherTag 3 1 1 [ty,index] (by decide))
  · let hit := eqn index depth
    let Δ := hit :: Γ
    let Va := lexicalInstanceSyntax F Decl TV HV
    have held : D B Δ hit := ⟨.hypothesis List.mem_cons_self⟩
    have shift : G B Δ H (suc arg) ![arg,depth] :=
      exact_OpenShiftHitLiteralsFree Va (matrixShiftHit Va) dom name depth (withHyp inserted hit)
    have atZero := exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B α Δ arg depth arg
      (withHyp inserted hit) shift
    exact readNonBottom H arg depth ty index arg image
      ((exact_OpenLexicalSingletonRuns H B α Δ arg depth ty index).2.2 arg held shift atZero)
      (withHyp actual hit) (exact_OpenLiteralOtherTag 3 0 1 [dom,name] (by decide))
  · let later := ltF depth index
    let Δ := later :: Γ
    have held : D B Δ later := ⟨.hypothesis List.mem_cons_self⟩
    apply orderCases Δ depth index goal held
    intro β j Θ gap keep ⟨diff⟩
    let d := depth.relabel j
    let t := ty.relabel j
    let i := index.relabel j
    let lower := OrdinaryArithmetic.addTerm d gap
    have across : ∀ p ∈ Γ, p.relabel j ∈ Θ := fun p mem => keep p (List.mem_cons_of_mem later mem)
    have above := renameInto held j Θ keep
    simp only [later,orderRename] at above
    have pred : D B Θ (eqn i (suc lower)) := ⟨trans (symm diff) (addSucc d gap)⟩
    have row := (exact_OpenLexicalSingletonRuns H B β Θ (arg.relabel j) d t i).2.1 lower above pred
    have atActual := renameInto actual j Θ across
    simp only [matrixColumnReportRename,boundTermRename] at atActual
    simp only [goal,unaryRename,zRelabel]
    exact readNonBottom H (arg.relabel j) d t i (boundTerm t lower) (image.relabel j) row
      atActual (exact_OpenLiteralOtherTag 3 1 1 [t,lower] (by decide))

#print axioms exact_OpenFreeInsertedBoundNonBottom

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomBoundProofV1
