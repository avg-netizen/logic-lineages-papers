module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedOrdinary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
  (exact_OpenMatrixInterchangeChild exact_MatrixPassUnderBinder)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
  (exact_MatrixInterchangeCompare matrixInterchangeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem keyRename (binder : Bool) (fixed child : OTerm α) (j : α → β) :
    (unaryInterchangeKey binder fixed child).relabel j =
    unaryInterchangeKey binder (fixed.relabel j) (child.relabel j) := by
  cases binder
  · exact ordinaryRename fixed child j
  · exact lambdaRename fixed child j

private theorem depthRename (binder : Bool) (depth : OTerm α) (j : α → β) :
    (unaryInterchangeDepth binder depth).relabel j = unaryInterchangeDepth binder (depth.relabel j) := by
  cases binder
  · rfl
  · exact sucRelabel depth j

private theorem fieldLess (binder : Bool) (fixed child : OTerm α) :
    D B Γ (ltF child (unaryInterchangeKey binder fixed child)) := by
  cases binder
  · exact exact_PackedRawFieldBound B α Γ (numeral 4) [fixed,child] child (by simp)
  · exact exact_PackedRawFieldBound B α Γ (numeral 2) [fixed,child] child (by simp)

private theorem project (binder : Bool) (F : Program 3) (input base d fixed raw out : OTerm α)
    (child : D B Γ (matrixPass binder F input base (unaryInterchangeDepth binder d) raw out)) :
    D B Γ (matrixPass true F input base d
      (unaryInterchangeKey binder fixed raw) (unaryInterchangeKey binder fixed out)) := by
  let n := OrdinaryArithmetic.addTerm base d
  cases binder
  · exact exact_MatrixProjectedOrdinary F B α Γ input n fixed raw out child
  · exact exact_MatrixProjectedLambda F input n fixed raw out
      ((exact_MatrixPassUnderBinder true F B α Γ input base d raw out).mp child)

private theorem childCongr (binder : Bool) (fixed lo ro : OTerm α) (equal : D B Γ (eqn lo ro)) :
    D B Γ (eqn (unaryInterchangeKey binder fixed lo) (unaryInterchangeKey binder fixed ro)) := by
  have tail := exact_OpenStrictArrowRetape lo z ro z equal ⟨refl z⟩
  have rest := exact_OpenStrictArrowRetape fixed (rawCons lo z) fixed (rawCons ro z) ⟨refl fixed⟩ tail
  cases binder
  · exact exact_OpenStrictArrowRetape (numeral 4) _ (numeral 4) _ ⟨refl _⟩ rest
  · exact exact_OpenStrictArrowRetape (numeral 2) _ (numeral 2) _ ⟨refl _⟩ rest

set_option maxHeartbeats 610000 in
theorem exact_OpenMatrixInterchangeUnary : OpenMatrixInterchangeUnary := by
  intro binder F G J L B α Γ fixed child a b c e af bf cf ef d li lo ri ro raw prior policy actual
  apply exact_OpenMatrixInterchangeChild binder F G J L B α Γ raw child a b c e af bf cf ef
    (unaryInterchangeDepth binder d) (eqn lo ro) (fieldLess binder fixed child) prior policy
  intro β j Δ cli clo cri cro keep runs equal
  let k := fixed.relabel j
  let x := child.relabel j
  let p := a.relabel j
  let q := b.relabel j
  let r := c.relabel j
  let s := e.relabel j
  let p₀ := af.relabel j
  let q₀ := bf.relabel j
  let r₀ := cf.relabel j
  let s₀ := ef.relabel j
  let n := d.relabel j
  let make := unaryInterchangeKey binder k
  have original := matrixInterchangeReportsRename true F G J L raw a b c e af bf cf ef d li lo ri ro j keep actual
  simp only [raw,keyRename] at original
  change MatrixInterchangeReports binder F G J L B Δ x p q r s p₀ q₀ r₀ s₀
    ((unaryInterchangeDepth binder d).relabel j) cli clo cri cro at runs
  simp only [depthRename] at runs
  have replay : MatrixInterchangeReports true F G J L B Δ (make x)
      p q r s p₀ q₀ r₀ s₀ n (make cli) (make clo) (make cri) (make cro) :=
    ⟨project binder F p p₀ n k x cli runs.leftInner,
      project binder G q q₀ n k cli clo runs.leftOuter,
      project binder J r r₀ n k x cri runs.rightInner,
      project binder L s s₀ n k cri cro runs.rightOuter⟩
  rw [eqnRelabel]
  exact exact_MatrixInterchangeCompare true F G J L B β Δ (make x) p q r s p₀ q₀ r₀ s₀ n
    (li.relabel j) (lo.relabel j) (ri.relabel j) (ro.relabel j)
    (make cli) (make clo) (make cri) (make cro) original replay (childCongr binder k clo cro equal)

#print axioms exact_OpenMatrixInterchangeUnary

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryProofV1
