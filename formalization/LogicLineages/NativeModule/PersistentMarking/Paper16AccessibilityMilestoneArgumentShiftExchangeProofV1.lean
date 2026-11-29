module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1

/-! Frozen target SHA256e9bacebd1a56260d454fe022acc118b2b4ad41274b192c8a45206b0ed7b974d6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms imageExchange imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)

open Paper16AccessibilityMilestoneArgumentShiftExchangeTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionProofV1 (exact_OpenExchangeMatrixImages)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

attribute [local irreducible] programGraph

theorem exact_OpenShiftMatrixRawExchange : OpenShiftMatrixRawExchange := by
  intro P B α Γ amount cutoff a b left right leftSyntax rightSyntax edge leftRun rightRun
  let R : ExchangeImagePrograms := { P with bound := matrixShiftBound }
  have first : D B Γ (matrixColumnReport true R.bound amount cutoff a left) := by
    simpa only [matrixColumnReport,R,matrixShiftValue,if_true] using leftRun
  have second : D B Γ (matrixColumnReport true R.bound amount cutoff b right) := by
    simpa only [matrixColumnReport,R,matrixShiftValue,if_true] using rightRun
  have result := exact_OpenExchangeMatrixImages R true B α Γ a b amount cutoff left right
    leftSyntax rightSyntax edge first second
  simpa only [R,imageExchange] using result

theorem exact_OpenInstalledShiftRawExchange : OpenInstalledShiftRawExchange := by
  intro P V headers B α Γ amount a b left right leftSyntax rightSyntax validA validB edge leftRun rightRun
  have first := (exact_OpenInstalledMatrixShiftReport V headers B α Γ a amount (suc left) validA).1 leftRun
  have second := (exact_OpenInstalledMatrixShiftReport V headers B α Γ b amount (suc right) validB).1 rightRun
  exact exact_OpenShiftMatrixRawExchange P B α Γ amount z a b left right
    leftSyntax rightSyntax edge first second

#print axioms exact_OpenShiftMatrixRawExchange
#print axioms exact_OpenInstalledShiftRawExchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeProofV1
