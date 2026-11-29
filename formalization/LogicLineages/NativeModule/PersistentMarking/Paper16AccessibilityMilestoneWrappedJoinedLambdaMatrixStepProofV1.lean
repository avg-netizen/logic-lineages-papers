module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixAttachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 1b1550a7c36d28be4363da390b80a368013b96e59f1bd1a8557e077be6c28631. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z zRelabel)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonContext)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
  (exact_PreviousScopedRawMatrix rawMatrixBelowRename rawMatrixOutputIntro rawMatrixOutputOpen rawMatrixOutputRename)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1
  (rawMatrixBefore rawMatrixOutput)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixAttachProofV1 (exact_OpenActualLambdaMatrixAttach)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixChildProofV1 (exact_OpenActualLambdaMatrixChild)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixStepTargetsV1

attribute [local irreducible] programGraph

private theorem modeRename {α β : Type} (strict : Bool) (input freeType freeName : OTerm α) (j : α → β) :
    (if strict then eqn input (namedTerm 0 freeType freeName) else eqn z z).relabel j =
      (if strict then eqn (input.relabel j) (namedTerm 0 (freeType.relabel j) (freeName.relabel j)) else eqn z z) := by
  cases strict <;> simp only [Bool.false_eq_true,if_false,if_true,eqnRelabel,namedRename,zRelabel]

theorem exact_OpenActualLambdaMatrixStep : OpenActualLambdaMatrixStep := by
  intro S K F Decl DA R TV HV fallback leaf Qr s Pl Tg base V Va baseM Q C M Ann other old P
    decl headers A rawEq B α Γ strict input freeType freeName depth src dst ty q w r left right parsed
    d a inner e b localRoots mode scopeReport destParser tape rightSource parts childOwn earlier
  let goal := rawMatrixOutput strict A.raw dst ty left right
  apply exact_OpenActualLambdaMatrixChild S K F Decl DA R TV HV fallback leaf Qr decl headers A rawEq
    B α Γ input depth src dst ty q w r left right parsed d a inner e b goal localRoots tape.argument
    scopeReport destParser tape.sourceWindow rightSource tape.leftColumn tape.rightColumn parts childOwn
  intro β j Δ cod ma mb parsed' sourceCtx targetCtx keep smaller pushed valid child imageL imageR
  let Ctx := singletonContext Pl
  let v : Fin 12 → OTerm β := ![input.relabel j,freeType.relabel j,freeName.relabel j,
    suc (depth.relabel j),sourceCtx,targetCtx,cod,a.relabel j,b.relabel j,ma,mb,parsed']
  have strictHere := renameInto mode j Δ keep
  rw [modeRename] at strictHere
  have facts : D B Δ (rawMatrixBefore Va Ctx Q M A.raw strict (inner.relabel j) v) := by
    unfold rawMatrixBefore v
    exact andI strictHere (andI child.argument (andI pushed (andI valid
      (andI child.source (andI child.sourceWindow (andI child.leftColumn (andI child.rightColumn
        (andI child.leftWindow child.rightWindow))))))))
  have before := renameInto earlier j Δ keep
  rw [rawMatrixBelowRename] at before
  have found := exact_PreviousScopedRawMatrix Va Ctx Q M A.raw strict
    (w.relabel j) (inner.relabel j) v smaller before facts
  have imageWindowL := renameInto tape.leftWindow j Δ keep
  have imageWindowR := renameInto tape.rightWindow j Δ keep
  rw [windowRename] at imageWindowL imageWindowR
  apply rawMatrixOutputOpen strict A.raw targetCtx cod ma mb (goal.relabel j) found
  intro γ k Ω cert stay replay
  have leftWindow := renameInto imageWindowL k Ω stay
  have rightWindow := renameInto imageWindowR k Ω stay
  rw [windowRename] at leftWindow rightWindow
  have leftEq := renameInto imageL k Ω stay
  have rightEq := renameInto imageR k Ω stay
  simp only [eqnRelabel,lambdaRename] at leftEq rightEq
  have step : D B Ω (Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1.rootMatrixResult
      strict A.raw (rawCons ((d.relabel j).relabel k) ((dst.relabel j).relabel k))
      (cod.relabel k) (ma.relabel k) cert (mb.relabel k)) := by
    simpa only [targetCtx,rawConsRename] using replay
  have lifted := exact_OpenActualLambdaMatrixAttach S K F Decl DA R TV HV fallback leaf Qr A rawEq
    B γ Ω strict ((dst.relabel j).relabel k) ((ty.relabel j).relabel k) ((d.relabel j).relabel k)
    (cod.relabel k) ((left.relabel j).relabel k) ((right.relabel j).relabel k) (ma.relabel k) (mb.relabel k) cert
    leftWindow rightWindow leftEq rightEq step
  have done := rawMatrixOutputIntro strict A.raw ((dst.relabel j).relabel k) ((ty.relabel j).relabel k)
    ((left.relabel j).relabel k) (lambdaWitnessTerm cert) ((right.relabel j).relabel k) lifted
  simpa only [goal,rawMatrixOutputRename] using done

#print axioms exact_OpenActualLambdaMatrixStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixStepProofV1
