module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLambdaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (singletonSyntax)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof (exact_OpenSingletonSyntax)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBound boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenLambdaProof
  (exact_OpenSingletonBoundOtherTag exact_OpenSingletonBoundOtherTagRecover)
open NumberedWindowInternalLiteralSingletonLambdaOpenCasesProof
  (exact_OpenSingletonLambdaOtherTag exact_OpenSingletonLambdaOtherTagRecover)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenMatrixSeedValue : OpenMatrixSeedValue := by
  intro V H B α Γ arg depth node out inserted syntaxReport
  let xs : Fin 3 → OTerm α := ![arg,depth,node]
  let R := singletonMatrixValue (boundInstance H)
  have guard := exact_OpenSingletonSyntax V arg depth node inserted syntaxReport
  exact ⟨fun held => successorBranchElim (singletonSyntax V) (constantZero 3) R out z xs guard held,
    fun held => successorBranchIntro (singletonSyntax V) (constantZero 3) R out z xs guard held⟩

theorem exact_OpenInstalledMatrixDispatch : OpenInstalledMatrixDispatch := by
  intro V H B α Γ tag fields arg depth out node noZero noOne noTwo noThree inserted parsed
  let S := shiftHitLiterals V H
  let W := matrixFallbackAt V H
  let inner := singletonBound V S W
  have matrix := exact_OpenMatrixSeedValue V S B α Γ arg depth node out inserted parsed
  constructor
  · intro held
    have inside := exact_OpenSingletonLambdaOtherTagRecover V S inner tag fields arg depth out
      noZero noOne noTwo noThree inserted parsed held
    exact matrix.mp (exact_OpenSingletonBoundOtherTagRecover V S W tag fields arg depth out
      noZero noOne noThree inserted parsed inside)
  · intro supplied
    have inside := exact_OpenSingletonBoundOtherTag V S W tag fields arg depth out
      noZero noOne noThree inserted parsed (matrix.mpr supplied)
    exact exact_OpenSingletonLambdaOtherTag V S inner tag fields arg depth out
      noZero noOne noTwo noThree inserted parsed inside

#print axioms exact_OpenMatrixSeedValue
#print axioms exact_OpenInstalledMatrixDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1
