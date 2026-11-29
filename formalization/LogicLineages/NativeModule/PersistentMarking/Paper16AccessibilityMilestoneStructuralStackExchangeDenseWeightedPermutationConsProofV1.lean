module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseDefinitions
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsAgreementProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountMembershipChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseFoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseReinsertProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof

/-! Match the actual head by count, erase and reinsert its one occurrence,
then cancel that common literal head and recurse on the strict left tail. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountConsAgreementProof (exact_LiteralConsCancellation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverTransitivity)
open NumberedWindowInternalLiteralCountMembershipChecks (exact_OpenLiteralCountMembershipForward)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalLiteralScratchEraseFoundProof (found)
open NumberedWindowInternalLiteralScratchEraseReinsertProof (reinsertOfMember)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1 (exact_DenseArgumentFoldConsRecover)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseProofV1 (exact_OpenDenseWeightedErase)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationScopeProofV1 (exact_SmallerWeightedPermutation)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_WeightedPermutationCons (weight : Program 1)
    (left right head tail acc bit rest rebuilt l r hw tw rw' : OTerm α)
    (prior : D B Γ (weightedPermBelow weight left))
    (perm : D B Γ (programGraph permutation (suc z) ![left,right]))
    (lc : D B Γ (programGraph consCode left ![head,tail]))
    (erase : D B Γ (programGraph state acc ![right,head]))
    (coords : D B Γ (codePair acc bit rest))
    (rc : D B Γ (programGraph consCode rebuilt ![head,rest]))
    (ml : D B Γ (unary (denseArgumentFold weight) l left))
    (mr : D B Γ (unary (denseArgumentFold weight) r right))
    (headWeight : D B Γ (unary weight hw head))
    (tailWeight : D B Γ (unary (denseArgumentFold weight) tw tail))
    (restWeight : D B Γ (unary (denseArgumentFold weight) rw' rest)) :
    D B Γ (eqn l r) := by
  have leftHit := headMember left head tail head lc ⟨refl head⟩
  have rightHit := exact_OpenLiteralCountMembershipForward B α Γ left right head perm leftHit
  have reported := found right head acc bit rest erase coords rightHit
  have yes : D B Γ (codePair acc (suc z) rest) :=
    headTransport pairing acc bit (suc z) (Fin.cons rest Fin.elim0) reported coords
  have compared := reinsertOfMember right head acc bit rest rebuilt erase coords rightHit rc
  have both := exact_LiteralObserverTransitivity left right rebuilt perm compared
  have child := exact_LiteralConsCancellation head tail rest left rebuilt lc rc both
  have less := consTailDescent left head tail lc
  have same := exact_SmallerWeightedPermutation weight tail left rest tw rw' prior less child tailWeight restWeight
  have leftMerge := exact_DenseArgumentFoldConsRecover weight left head tail hw tw l lc headWeight tailWeight ml
  have rightMerge := exact_OpenDenseWeightedErase weight B α Γ right head acc rest r rw' hw erase yes mr restWeight headWeight
  have moved := exchangeImagePairTape denseMeasureMerge hw tw hw rw' l ⟨refl hw⟩ same leftMerge
  exact valueUnique denseMeasureMerge l r ![hw,rw'] moved rightMerge

#print axioms exact_WeightedPermutationCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationConsProofV1
