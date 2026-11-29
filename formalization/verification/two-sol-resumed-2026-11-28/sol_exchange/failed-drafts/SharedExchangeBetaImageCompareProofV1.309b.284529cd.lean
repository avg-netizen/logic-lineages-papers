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
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1 (exact_OpenLexicalSingletonTwoOrderAtZero)

attribute [local irreducible] programGraph

theorem exact_OpenObservedBetaImageCompare : OpenObservedBetaImageCompare := by
  intro F Decl TV HV B α Γ outside depth inside body result newInside newBody observed right V M U
    outsideOK insideOK mappedOK original replay link second left
  have headers := exact_LexicalInstanceHeaders F Decl TV HV
  have first : D B Γ (matrixColumnReport true M inside z body result) :=
    exact_OpenInstalledMatrixPositive V (matrixShiftHit V) headers B α Γ inside body result original
  have last : D B Γ (matrixColumnReport true M newInside z newBody observed) :=
    exact_OpenInstalledMatrixPositive V (matrixShiftHit V) headers B α Γ newInside newBody observed replay
  have same : D B Γ (eqn right observed) :=
    exact_OpenLexicalSingletonTwoOrderAtZero F Decl TV HV B α Γ body outside inside newInside depth
      result right newBody observed outsideOK insideOK mappedOK link first left second last
  exact outputTransport U (suc observed) (suc right) ![newInside,newBody] (same.map (fun e => congSuc (symm e))) replay

#print axioms exact_OpenObservedBetaImageCompare

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareProofV1
