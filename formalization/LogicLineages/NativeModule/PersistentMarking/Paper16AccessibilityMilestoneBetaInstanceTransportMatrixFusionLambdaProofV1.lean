module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1 (exact_MatrixLambdaIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
  (exact_MatrixTermRowAtPositiveKey exact_MatrixSuccessorKeyPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
  (exact_MatrixFusionChild exact_MatrixFusionParent)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- The actually observed term projection at the next depth determines
the whole physical lambda row. Its other column is read by the original
matrix instead of supplied by an independent assumption. -/
theorem exact_MatrixProjectedLambda (bound : Program 3) (input depth dom body result : OTerm α)
    (child : D B Γ (programGraph (singletonMatrixValue bound) (suc result) ![input,suc depth,body])) :
    D B Γ (programGraph (singletonMatrixValue bound) (suc (lambdaTerm dom result))
      ![input,depth,lambdaTerm dom body]) := by
  let P := singletonMatrixValue bound
  let goal := programGraph P (suc (lambdaTerm dom result)) ![input,depth,lambdaTerm dom body]
  apply exact_MatrixTermRowAtPositiveKey bound B α Γ input (suc depth) body result goal
    (exact_MatrixSuccessorKeyPositive depth body) child
  intro β j Δ args _ row
  simp only [sucRelabel] at row
  simp only [goal,programRename,tripleInputsRename,sucRelabel,lambdaRename]
  exact exact_MatrixLambdaIntro bound B β Δ (input.relabel j) (depth.relabel j)
    (dom.relabel j) (body.relabel j) (result.relabel j) args row

set_option maxHeartbeats 520000 in
theorem exact_MatrixFusionLambda : MatrixFusionLambda := by
  intro F G J B α Γ dom body env arg pushed depth intermediate result raw earlier policy
  let A := matrixColumnReport true F env (suc depth) raw intermediate ⊓
    matrixColumnReport true J pushed depth raw result
  let Δ := A :: Γ
  let goal := matrixColumnReport true G arg depth intermediate result
  have observed : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have hi : D B Δ (matrixColumnReport true F env (suc depth) raw intermediate) :=
    ⟨Derivation.conjunctionLeft observed⟩
  have lo : D B Δ (matrixColumnReport true J pushed depth raw result) :=
    ⟨Derivation.conjunctionRight observed⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixFusionChild true F G J B α Δ raw body env arg pushed (suc depth) goal
    (exact_CancellationFieldRank 2 body [dom,body] (by simp)) (withHyp earlier A) (withHyp policy A)
  intro β j Θ h l keep high low middle
  simp only [sucRelabel] at high low middle
  let e := env.relabel j
  let a := arg.relabel j
  let p := pushed.relabel j
  let d := depth.relabel j
  let t := dom.relabel j
  let b := body.relabel j
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,lambdaRename,sucRelabel] at big small
  have complete := exact_MatrixFusionParent true F G J B β Θ (lambdaTerm t b) e a p d
    (lambdaTerm t h) (lambdaTerm t l) (intermediate.relabel j) (result.relabel j)
    (exact_MatrixProjectedLambda F e (suc d) t b h high)
    (exact_MatrixProjectedLambda J p d t b l low)
    (exact_MatrixProjectedLambda G a d t h l middle)
    big small
  simpa only [goal,matrixColumnReportRename] using complete

#print axioms exact_MatrixProjectedLambda
#print axioms exact_MatrixFusionLambda

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
