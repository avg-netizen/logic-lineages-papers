module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1 (exact_OpenLexicalSingletonTwoOrderAtZero)

attribute [local irreducible] programGraph

private theorem atInstalledZero (V : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 1)
    (headers : HeaderedSyntaxLeaf V) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input raw out : ID1Completion.InternalGraphComposition.OTerm α)
    (run : D B Γ (programGraph (matrixBetaAt V (matrixShiftHit V)) (suc out) ![input,raw])) :
    D B Γ (matrixColumnReport true (boundInstance (shiftHitLiterals V (matrixShiftHit V))) input z raw out) := by
  have cell : D B Γ (programGraph
      (singletonMatrixValue (boundInstance (shiftHitLiterals V (matrixShiftHit V)))) (suc out) ![input,z,raw]) :=
    exact_OpenInstalledMatrixPositive V (matrixShiftHit V) headers B α Γ input raw out run
  exact cell

set_option Elab.async false in
set_option maxHeartbeats 180000 in
theorem exact_OpenObservedBetaImageCompare : OpenObservedBetaImageCompare := by
  intro F Decl TV HV B α Γ outside depth inside body result newInside newBody observed right V M U
    outsideOK insideOK mappedOK original replay link second left
  have headers : HeaderedSyntaxLeaf V := exact_LexicalInstanceHeaders F Decl TV HV
  have oldRun : D B Γ (programGraph (matrixBetaAt V (matrixShiftHit V)) (suc result) ![inside,body]) := original
  have newRun : D B Γ (programGraph (matrixBetaAt V (matrixShiftHit V)) (suc observed) ![newInside,newBody]) := replay
  have first : D B Γ (matrixColumnReport true M inside z body result) :=
    atInstalledZero V headers B α Γ inside body result oldRun
  have last : D B Γ (matrixColumnReport true M newInside z newBody observed) :=
    atInstalledZero V headers B α Γ newInside newBody observed newRun
  have same : D B Γ (eqn right observed) :=
    exact_OpenLexicalSingletonTwoOrderAtZero F Decl TV HV B α Γ body outside inside newInside depth
      result right newBody observed outsideOK insideOK mappedOK link first left second last
  have moved : D B Γ (eqn (suc observed) (suc right)) := same.map (fun e => congSuc (symm e))
  exact outputTransport U (suc observed) (suc right) ![newInside,newBody] moved replay

#print axioms exact_OpenObservedBetaImageCompare

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareProofV1
