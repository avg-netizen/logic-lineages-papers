module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1 (exact_OpenMatrixInterchangeChild)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
  (interchangeBelowRename interchangeBoundRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
  (exact_MatrixInterchangeCompare matrixInterchangeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem keyRename (kind : MatrixBinaryConstructor) (h t i lhs rhs : OTerm α) (j : α → β) :
    (binaryInterchangeKey kind h t i lhs rhs).relabel j =
    binaryInterchangeKey kind (h.relabel j) (t.relabel j) (i.relabel j) (lhs.relabel j) (rhs.relabel j) := by
  cases kind
  · exact numberedRename h t i lhs rhs j
  · exact auxiliaryRename h t lhs rhs j
  · exact rawConsRename lhs rhs j

private theorem smaller (kind : MatrixBinaryConstructor) (h t i lhs rhs : OTerm α) :
    let raw := binaryInterchangeKey kind h t i lhs rhs
    D B Γ (ltF lhs raw) ∧ D B Γ (ltF rhs raw) := by
  cases kind
  · exact ⟨exact_PackedRawFieldBound B α Γ (numeral 5) [h,t,i,lhs,rhs] lhs (by simp),
      exact_PackedRawFieldBound B α Γ (numeral 5) [h,t,i,lhs,rhs] rhs (by simp)⟩
  · exact ⟨exact_PackedRawFieldBound B α Γ (numeral 6) [h,t,lhs,rhs] lhs (by simp),
      exact_PackedRawFieldBound B α Γ (numeral 6) [h,t,lhs,rhs] rhs (by simp)⟩
  · exact exact_OpenRawConsBounds B α Γ lhs rhs

private theorem project (kind : MatrixBinaryConstructor) (F : Program 3)
    (input base d h t i lhs rhs left right : OTerm α)
    (first : D B Γ (matrixPass (firstInterchangeTerm kind) F input base d lhs left))
    (second : D B Γ (matrixPass (secondInterchangeTerm kind) F input base d rhs right)) :
    D B Γ (matrixPass (binaryInterchangeTerm kind) F input base d (binaryInterchangeKey kind h t i lhs rhs)
      (binaryInterchangeKey kind h t i left right)) := by
  let n := OrdinaryArithmetic.addTerm base d
  cases kind
  · exact exact_MatrixProjectedNumbered F B α Γ input n h t i lhs rhs left right first second
  · exact exact_MatrixProjectedApplication F B α Γ input n h t lhs rhs left right first second
  · exact exact_MatrixProjectedCons F B α Γ input n lhs rhs left right first second

private theorem childCongr (kind : MatrixBinaryConstructor) (h t i lhs rhs left right : OTerm α)
    (leftEq : D B Γ (eqn lhs left)) (rightEq : D B Γ (eqn rhs right)) :
    D B Γ (eqn (binaryInterchangeKey kind h t i lhs rhs) (binaryInterchangeKey kind h t i left right)) := by
  have tail := exact_OpenStrictArrowRetape rhs z right z rightEq ⟨refl z⟩
  have args := exact_OpenStrictArrowRetape lhs (rawCons rhs z) left (rawCons right z) leftEq tail
  let ary := rawCons lhs (rawCons rhs z)
  let ary' := rawCons left (rawCons right z)
  cases kind
  · have withNumber := exact_OpenStrictArrowRetape i ary i ary' ⟨refl i⟩ args
    have withTy := exact_OpenStrictArrowRetape t (rawCons i ary) t (rawCons i ary') ⟨refl t⟩ withNumber
    have withHead := exact_OpenStrictArrowRetape h _ h _ ⟨refl h⟩ withTy
    exact exact_OpenStrictArrowRetape (numeral 5) _ (numeral 5) _ ⟨refl _⟩ withHead
  · have withCod := exact_OpenStrictArrowRetape t ary t ary' ⟨refl t⟩ args
    have withDom := exact_OpenStrictArrowRetape h _ h _ ⟨refl h⟩ withCod
    exact exact_OpenStrictArrowRetape (numeral 6) _ (numeral 6) _ ⟨refl _⟩ withDom
  · exact exact_OpenStrictArrowRetape lhs rhs left right leftEq rightEq

set_option maxHeartbeats 930000 in
theorem exact_OpenMatrixInterchangeBinary : OpenMatrixInterchangeBinary := by
  intro kind F G J L B α Γ h t i lhs rhs a b c e af bf cf ef d li lo ri ro raw prior policy actual
  let parent := binaryInterchangeTerm kind
  let first := firstInterchangeTerm kind
  let second := secondInterchangeTerm kind
  let goal := eqn lo ro
  have lower := smaller (B := B) (Γ := Γ) kind h t i lhs rhs
  apply exact_OpenMatrixInterchangeChild first F G J L B α Γ raw lhs a b c e af bf cf ef
    d goal lower.1 prior policy
  intro β j Δ ali alo ari aro keep leftRuns leftEq
  let q := raw.relabel j
  have rightLess := renameInto lower.2 j Δ keep
  have less := renameInto prior j Δ keep
  have rule := renameInto policy j Δ keep
  simp only [orderRename] at rightLess
  simp only [interchangeBelowRename] at less
  simp only [interchangeBoundRename] at rule
  apply exact_OpenMatrixInterchangeChild second F G J L B β Δ q (rhs.relabel j)
    (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
    (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) (d.relabel j)
    (goal.relabel j) rightLess less rule
  intro γ k Ξ bli blo bri bro stay rightRuns rightEq
  let m := k ∘ j
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  let p := a.relabel m
  let q' := b.relabel m
  let r := c.relabel m
  let s := e.relabel m
  let pa := af.relabel m
  let qa := bf.relabel m
  let ra := cf.relabel m
  let sa := ef.relabel m
  let n := d.relabel m
  let x := lhs.relabel m
  let y := rhs.relabel m
  let make := binaryInterchangeKey kind (h.relabel m) (t.relabel m) (i.relabel m)
  have original := matrixInterchangeReportsRename parent F G J L raw a b c e af bf cf ef d li lo ri ro
    m retain actual
  simp only [raw,keyRename] at original
  have left := matrixInterchangeReportsRename first F G J L (lhs.relabel j)
    (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
    (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) (d.relabel j)
    ali alo ari aro k stay leftRuns
  simp only [Term.relabel_relabel] at left rightRuns
  have equality := renameInto leftEq k Ξ stay
  simp only [eqnRelabel] at equality
  have replay : MatrixInterchangeReports parent F G J L B Ξ (make x y)
      p q' r s pa qa ra sa n (make (ali.relabel k) bli) (make (alo.relabel k) blo)
      (make (ari.relabel k) bri) (make (aro.relabel k) bro) :=
    ⟨project kind F p pa n _ _ _ x y (ali.relabel k) bli left.leftInner rightRuns.leftInner,
      project kind G q' qa n _ _ _ (ali.relabel k) bli (alo.relabel k) blo
        left.leftOuter rightRuns.leftOuter,
      project kind J r ra n _ _ _ x y (ari.relabel k) bri left.rightInner rightRuns.rightInner,
      project kind L s sa n _ _ _ (ari.relabel k) bri (aro.relabel k) bro
        left.rightOuter rightRuns.rightOuter⟩
  rw [formulaRelabelComposition]
  simp only [goal,eqnRelabel]
  exact exact_MatrixInterchangeCompare parent F G J L B γ Ξ (make x y) p q' r s pa qa ra sa n
    (li.relabel m) (lo.relabel m) (ri.relabel m) (ro.relabel m)
    (make (ali.relabel k) bli) (make (alo.relabel k) blo) (make (ari.relabel k) bri) (make (aro.relabel k) bro)
    original replay (childCongr kind _ _ _ _ _ _ _ equality rightEq)

#print axioms exact_OpenMatrixInterchangeBinary

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryProofV1
