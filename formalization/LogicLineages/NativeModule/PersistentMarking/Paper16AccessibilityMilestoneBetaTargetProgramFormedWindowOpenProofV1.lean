module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneNamedLeafMemoProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverInstallNonAuxWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIntroduction)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalAdditionLawsProof (leftZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaSyntaxRowTargets (lambdaPrior)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalCoverInstallNonAuxWindowProof (exact_OpenCoverInstallNonAuxWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open Paper16AccessibilityMilestoneNamedLeafMemoProofV2 (exact_NonAuxCoveredWindow)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (tagAccept)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1 (exact_OpenFiniteResultBase)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront typeFront)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow lambdaTag reportsOne clipOne)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow boundWindowValue)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow variableWindowValue variableResult)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2 (lambdaFormationBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationOpenProofV1 (exact_OpenLambdaFormationAtBase)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem clipArrow (F : Program 2) (ctx dom cod child : OTerm α)
    (held : D B Γ (programGraph F (suc (rawCons dom cod)) ![ctx,lambdaTerm dom child])) :
    D B Γ (programGraph (lambdaClipWindow F) (suc (rawCons dom cod)) ![ctx,lambdaTerm dom child]) := by
  let raw := lambdaTerm dom child
  let result := rawCons dom cod
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 2) (packedBody [dom,child])
  have head : D B Γ (unary cellHead (numeral 2) raw) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have yes := liftRawReport lambdaTag ctx raw (suc z) (tagAccept cellHead 2 raw head)
  have positive : D B Γ (ltF z result) := by
    apply actualOriginalOrderIntroduction B α Γ z result (pairTerm dom cod)
    rw [onEquality]
    exact ⟨leftZero result⟩
  have aboveOne : D B Γ (ltF (suc z) (suc result)) := successorOrder z result positive
  have different := rejectBackwardOrder (suc result) (suc z) aboveOne
  have off : D B Γ (programGraph (reportsOne F) z xs) := by
    apply compositionValue equalityTest ![F,literal 2 1] z xs ![suc result,numeral 1] different
    intro i
    exact Fin.cases held (Fin.cases (literalGraph 1 xs) (fun j => Fin.elim0 j)) i
  have clipped : D B Γ (programGraph (clipOne F) (suc result) xs) :=
    zeroBranchIntro (reportsOne F) F (constantZero 2) (suc result) xs off held
  exact successorBranchIntro (onRaw lambdaTag) F (clipOne F) (suc result) z xs yes clipped

set_option maxHeartbeats 400000 in
theorem exact_OpenFormedLambdaWindow : OpenFormedLambdaWindow := by
  intro s seed T V TV M B α Γ ctx dom cod child raw result base Q C
    domGrammar domType arrowWindow arrowGrammar childWindow valid coverage
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let prior := lambdaPrior dom child
  let F := lambdaFormationBase s seed T
  let inner := typeFront 3 1 F
  let atoms := typeFront 1 2 inner
  let clipped := lambdaClipWindow atoms
  let bound := boundFrontWindow T clipped
  have shape := actualLambdaLexicalShape (body := B) (Γ := Γ) dom child
  have z₃ := liftRawReport (header 3 1) ctx raw z shape.typeZero
  have z₁ := liftRawReport (header 1 2) ctx raw z shape.boundZero
  have z₀ := liftRawReport (header 0 2) ctx raw z shape.freeZero
  have formed := exact_OpenLambdaFormationAtBase s seed T B α Γ ctx dom cod child
    domGrammar domType arrowWindow childWindow
  have typeLeaf : D B Γ (programGraph inner (suc result) xs) :=
    zeroBranchIntro (onRaw (header 3 1)) F (branch F (constantZero 2) variableResult)
      (suc result) xs z₃ formed
  have atom : D B Γ (programGraph atoms (suc result) xs) :=
    zeroBranchIntro (onRaw (header 1 2)) inner (branch inner (constantZero 2) variableResult)
      (suc result) xs z₁ typeLeaf
  have clip := clipArrow atoms ctx dom cod child atom
  have keptBound : D B Γ (programGraph bound (suc result) xs) :=
    zeroBranchIntro (onRaw (header 1 2)) clipped (boundWindowValue T)
      (suc result) xs z₁ clip
  have free : D B Γ (programGraph (variableFrontWindow T bound) (suc result) xs) :=
    zeroBranchIntro (onRaw (header 0 2)) bound (variableWindowValue T)
      (suc result) xs z₀ keptBound
  have baseValue : D B Γ (programGraph base (suc result) xs) :=
    (exact_OpenFiniteResultBase s (variableFrontWindow T bound) B α Γ ctx raw result).mpr
      ⟨free,arrowGrammar⟩
  have strict := exact_OpenCoverInstallNonAuxWindow base T B α Γ ctx prior result shape.auxZero baseValue
  have sealed := (exact_OpenSealedWindow C s (strictAuxWindow base T) ctx result raw).2 strict coverage
  have memo := exact_NonAuxCoveredWindow C s base T (unitAuxSyntax V TV) B α Γ ctx prior result
    shape.auxZero baseValue valid coverage
  exact (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx result raw).mpr ⟨sealed,memo⟩

#print axioms exact_OpenFormedLambdaWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowOpenProofV1
