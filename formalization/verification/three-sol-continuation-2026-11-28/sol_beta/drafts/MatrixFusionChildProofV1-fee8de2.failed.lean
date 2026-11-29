module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (matrixColumnReportRename exact_MatrixColumnReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
  (fusionAtRawRename fusionBoundPolicyRename exact_MatrixFusionEarlierRaw exact_MatrixFusionAtRawUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixFusionAtColumn (term : Bool) (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α)
    (atRaw : D B Γ (fusionAtRaw F G J raw))
    (policy : D B Γ (fusionBoundPolicy F G J env arg pushed))
    (first : D B Γ (matrixColumnReport term F env (suc depth) raw intermediate))
    (last : D B Γ (matrixColumnReport term J pushed depth raw result)) :
    D B Γ (matrixColumnReport term G arg depth intermediate result) := by
  obtain ⟨scopedLaw⟩ := exact_MatrixFusionAtRawUse F G J raw
    ![env,arg,pushed,depth,intermediate,result] atRaw
  obtain ⟨localLaw⟩ := policy
  have pair := Derivation.implicationElimination scopedLaw localLaw
  obtain ⟨a⟩ := first
  obtain ⟨b⟩ := last
  cases term with
  | false =>
    exact ⟨Derivation.implicationElimination (Derivation.conjunctionRight pair)
      (Derivation.conjunctionIntroduction a b)⟩
  | true =>
    exact ⟨Derivation.implicationElimination (Derivation.conjunctionLeft pair)
      (Derivation.conjunctionIntroduction a b)⟩

theorem exact_MatrixFusionChild : MatrixFusionChild := by
  intro term F G J B α Γ raw child env arg pushed depth goal smaller earlier policy use
  have inductionAt := exact_MatrixFusionEarlierRaw F G J raw child smaller earlier
  apply exact_MatrixColumnReports term F B α Γ env (suc depth) child goal
  intro β j Δ intermediate keep first
  simp only [sucRelabel] at first
  apply exact_MatrixColumnReports term J B β Δ (pushed.relabel j) (depth.relabel j)
    (child.relabel j) (goal.relabel j)
  intro γ k Θ result stay last
  let n := k ∘ j
  have across : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have inductionAt' := renameInto inductionAt n Θ across
  rw [fusionAtRawRename] at inductionAt'
  have policy' := renameInto policy n Θ across
  rw [fusionBoundPolicyRename] at policy'
  have a := renameInto first k Θ stay
  simp only [matrixColumnReportRename,sucRelabel,Term.relabel_relabel] at a
  have b : D B Θ (matrixColumnReport term J (pushed.relabel n)
      (depth.relabel n) (child.relabel n) result) := by
    simpa only [n,Term.relabel_relabel] using last
  have combined := exact_MatrixFusionAtColumn term F G J (child.relabel n) (env.relabel n)
    (arg.relabel n) (pushed.relabel n) (depth.relabel n) (intermediate.relabel k) result
    inductionAt' policy' a b
  rw [formulaRelabelComposition]
  exact use γ n Θ (intermediate.relabel k) result across a b combined

private theorem replaceRaw (Q : Program 3) (arg depth old updated out : OTerm α)
    (equal : D B Γ (eqn old updated))
    (run : D B Γ (programGraph Q out ![arg,depth,old])) :
    D B Γ (programGraph Q out ![arg,depth,updated]) := by
  unfold programGraph at run ⊢
  apply graphInputTransport B α 3 Γ _ out ![arg,depth,old] ![arg,depth,updated] _ run
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl arg⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases equal (fun j => Fin.elim0 j))) i

theorem exact_MatrixFusionParent : MatrixFusionParent := by
  intro term F G J B α Γ raw env arg pushed depth hi lo intermediate result
    actualHi actualLo combined observedHi observedLo
  cases term with
  | false =>
    let P := matrixArgumentValue F
    let R := matrixArgumentValue J
    let Q := matrixArgumentValue G
    have sameIn := valueUnique P hi intermediate ![env,suc depth,raw] actualHi observedHi
    have sameOut := valueUnique R lo result ![pushed,depth,raw] actualLo observedLo
    exact outputTransport Q lo result ![arg,depth,intermediate] sameOut
      (replaceRaw Q arg depth hi intermediate lo sameIn combined)
  | true =>
    let P := singletonMatrixValue F
    let R := singletonMatrixValue J
    let Q := singletonMatrixValue G
    have sameIn := (valueUnique P (suc hi) (suc intermediate) ![env,suc depth,raw]
      actualHi observedHi).map cancelSuc
    have sameOut := valueUnique R (suc lo) (suc result) ![pushed,depth,raw] actualLo observedLo
    exact outputTransport Q (suc lo) (suc result) ![arg,depth,intermediate] sameOut
      (replaceRaw Q arg depth hi intermediate (suc lo) sameIn combined)

#print axioms exact_MatrixFusionAtColumn
#print axioms exact_MatrixFusionChild
#print axioms exact_MatrixFusionParent

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
