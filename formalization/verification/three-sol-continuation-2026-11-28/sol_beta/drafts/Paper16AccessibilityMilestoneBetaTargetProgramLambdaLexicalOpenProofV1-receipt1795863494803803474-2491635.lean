module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowOpenProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBodyCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverFittedMemoStepSelectionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue successorValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalAuxWindowOpenTargets (contextStep)
open NumberedWindowInternalAuxMeasureStepTargets (shapeCheck)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter currentKey)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow strictAuxUpdate strictAuxPositive)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverLambdaSyntaxRowTargets (lambdaPrior)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (lambdaLexicalBase lambdaPositive)
open NumberedWindowInternalCoverLambdaLexicalBodyCasesProof (actualLambdaBodyCases)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalCoverFittedMemoStepSelectionProof (exact_OpenSelectedFittedStepCases)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront typeFront)
open Paper16AccessibilityMilestoneTypeFrontWindowOpenProofV2 (lambdaClipUnderlying)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow boundWindowValue)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
  (variableFrontWindow variableWindowValue variableResult)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1 (exact_OpenFiniteResultBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem baseValueAtNonAuxStep (base : Program 2) (G : Program 1)
    (ctx prior ty old : OTerm α)
    (notAux : D B Γ (unary termShape z (suc prior)))
    (step : D B Γ (contextStep (strictAuxUpdate base G) (suc ty) prior old ctx)) :
    D B Γ (programGraph base (suc ty) ![ctx,suc prior]) := by
  let raw := suc prior
  let tape : Fin 4 → OTerm α := ![prior,old,ctx,z]
  have key : D B Γ (programGraph currentKey raw tape) :=
    unaryGraph .succ (.projection 0) raw prior tape (successorValue ![prior]) (projectionValue 0 tape)
  have rejected := unaryGraph termShape currentKey z raw tape notAux key
  have picked := zeroBranchElim shapeCheck (binaryAfter base (.projection 2) currentKey)
    (strictAuxPositive G) (suc ty) tape rejected step
  apply compositionRecover base ![.projection 2,currentKey] (suc ty) tape ![ctx,raw] picked
  intro i
  exact Fin.cases (projectionValue 2 tape) (Fin.cases key (fun k => Fin.elim0 k)) i

private theorem baseValueAtNonAuxWindow (base : Program 2) (G : Program 1)
    (ctx prior ty : OTerm α)
    (notAux : D B Γ (unary termShape z (suc prior)))
    (held : D B Γ (windowAt (strictAuxWindow base G) ctx ty (suc prior))) :
    D B Γ (programGraph base (suc ty) ![ctx,suc prior]) := by
  let goal := programGraph base (suc ty) ![ctx,suc prior]
  apply exact_OpenSelectedFittedStepCases base G prior ctx ty goal held
  intro β j Δ old keep step
  simp only [goal,programRename,binaryInputsRename,sucRelabel]
  have noAux := renameInto notAux j Δ keep
  simp only [unaryRename,zRelabel,sucRelabel] at noAux
  exact baseValueAtNonAuxStep base G (ctx.relabel j) (prior.relabel j) (ty.relabel j) old noAux step

private theorem lexicalPositive (s : Settings) (seed : Program 2) (T : Program 1)
    (ctx bind body result : OTerm α)
    (held : D B Γ (programGraph (lexicalResultBase s seed T) (suc result) ![ctx,lambdaTerm bind body])) :
    D B Γ (programGraph (lambdaPositive s seed T) (suc result) ![ctx,lambdaTerm bind body]) := by
  let raw := lambdaTerm bind body
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let L := lambdaLexicalBase s seed T
  let inner := typeFront 3 1 L
  let atom := typeFront 1 2 inner
  let clipped := lambdaClipWindow atom
  let bound := boundFrontWindow T clipped
  have shape := actualLambdaLexicalShape (body := B) (Γ := Γ) bind body
  have z₀ := liftRawReport (header 0 2) ctx raw z shape.freeZero
  have z₁ := liftRawReport (header 1 2) ctx raw z shape.boundZero
  have z₃ := liftRawReport (header 3 1) ctx raw z shape.typeZero
  have y₂ := liftRawReport (header 2 2) ctx raw (suc z) shape.lambdaYes
  have selected := ((exact_OpenFiniteResultBase s (variableFrontWindow T bound) B α Γ ctx raw result).mp held).1
  have atBound := zeroBranchElim (onRaw (header 0 2)) bound (variableWindowValue T)
    (suc result) xs z₀ selected
  have atClip := zeroBranchElim (onRaw (header 1 2)) clipped (boundWindowValue T)
    (suc result) xs z₁ atBound
  have atoms := lambdaClipUnderlying atom result xs atClip
  have atInner := zeroBranchElim (onRaw (header 1 2)) inner
    (branch inner (constantZero 2) variableResult) (suc result) xs z₁ atoms
  have atL := zeroBranchElim (onRaw (header 3 1)) L
    (branch L (constantZero 2) variableResult) (suc result) xs z₃ atInner
  exact successorBranchElim (onRaw (header 2 2)) seed (lambdaPositive s seed T)
    (suc result) z xs y₂ atL

theorem exact_LexicalResultLambdaChild : LexicalResultLambdaChild := by
  intro s seed T V TV M B α Γ ctx bind body result goal base Q held use
  let C := measuredStrictCover V TV M
  let raw := lambdaTerm bind body
  let prior := lambdaPrior bind body
  obtain ⟨sealed,_⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx result raw).mp held
  obtain ⟨strict,_⟩ := (exact_OpenSealedWindow C s (strictAuxWindow base T) ctx result raw).mp sealed
  have noAux := (actualLambdaLexicalShape (body := B) (Γ := Γ) bind body).auxZero
  have computed := baseValueAtNonAuxWindow base T ctx prior result noAux strict
  have lexical := lexicalPositive s seed T ctx bind body result computed
  exact actualLambdaBodyCases s seed T ctx bind body result goal lexical use

#print axioms exact_LexicalResultLambdaChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1
