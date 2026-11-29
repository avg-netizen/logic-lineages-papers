module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm addSucc)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel orderRename)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
  (exact_InterchangeAtUse exact_InterchangeEarlier interchangeBoundRename interchangeBelowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem matrixPassRename (term : Bool) (F : Program 3)
    (a base depth raw out : OTerm α) (j : α → β) :
    (matrixPass term F a base depth raw out).relabel j =
    matrixPass term F (a.relabel j) (base.relabel j) (depth.relabel j) (raw.relabel j) (out.relabel j) := by
  simp only [matrixPass,matrixColumnReportRename,addRelabel]

theorem exact_OpenMatrixPassCases : OpenMatrixPassCases := by
  intro term F B α Γ input base depth raw goal use
  apply exact_MatrixColumnReports term F B α Γ input (OrdinaryArithmetic.addTerm base depth) raw goal
  intro β j Δ out keep report
  simp only [addRelabel] at report
  exact use β j Δ out keep report

theorem exact_MatrixPassUnderBinder : MatrixPassUnderBinder := by
  intro term F B α Γ input base depth raw out
  let p := OrdinaryArithmetic.addTerm base (suc depth)
  let q := suc (OrdinaryArithmetic.addTerm base depth)
  have pair : D B Γ (eqn p q) := ⟨addSucc base depth⟩
  have move : ∀ (P : Program 3) (value a b : OTerm α), D B Γ (eqn a b) →
      D B Γ (programGraph P value ![input,a,raw]) → D B Γ (programGraph P value ![input,b,raw]) := by
    intro P value a b same done
    exact inputsTransport P value ![input,a,raw] ![input,b,raw]
      (fun i => Fin.cases ⟨refl input⟩ (Fin.cases same (Fin.cases ⟨refl raw⟩ (fun j => Fin.elim0 j))) i) done
  cases term
  · exact ⟨move (matrixArgumentValue F) out p q pair,
      move (matrixArgumentValue F) out q p (pair.map symm)⟩
  · exact ⟨move (singletonMatrixValue F) (suc out) p q pair,
      move (singletonMatrixValue F) (suc out) q p (pair.map symm)⟩

theorem exact_InterchangeColumnApply (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (law : D B Γ (interchangeColumn term F G J L raw a b c e af bf cf ef d li lo ri ro))
    (runs : MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d li lo ri ro) :
    D B Γ (eqn lo ro) := by
  obtain ⟨applyLaw⟩ := law
  exact (andIntro (andIntro runs.leftInner runs.leftOuter) (andIntro runs.rightInner runs.rightOuter)).map
    (Derivation.implicationElimination applyLaw)

theorem exact_InterchangeRowCompare (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (atRaw : D B Γ (interchangeAt F G J L raw))
    (policy : D B Γ (interchangeBound F G J L a b c e af bf cf ef))
    (runs : MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d li lo ri ro) :
    D B Γ (eqn lo ro) := by
  let vs : Fin 13 → OTerm α := ![a,b,c,e,af,bf,cf,ef,d,li,lo,ri,ro]
  obtain ⟨rule⟩ := exact_InterchangeAtUse F G J L raw vs atRaw
  have allowed : D B Γ (interchangeColumn true F G J L raw a b c e af bf cf ef d li lo ri ro ⊓
      interchangeColumn false F G J L raw a b c e af bf cf ef d li lo ri ro) :=
    policy.map (Derivation.implicationElimination rule)
  cases term
  · exact exact_InterchangeColumnApply false F G J L raw a b c e af bf cf ef d li lo ri ro (andRight allowed) runs
  · exact exact_InterchangeColumnApply true F G J L raw a b c e af bf cf ef d li lo ri ro (andLeft allowed) runs

private theorem twoPass (term : Bool) (F G : Program 3)
    (a b af bf d raw : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (first final : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixPass term F (a.relabel j) (af.relabel j) (d.relabel j) (raw.relabel j) first) →
      D B Δ (matrixPass term G (b.relabel j) (bf.relabel j) (d.relabel j) first final) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply exact_OpenMatrixPassCases term F B α Γ a af d raw goal
  intro β j Δ first retain left
  apply exact_OpenMatrixPassCases term G B β Δ (b.relabel j) (bf.relabel j) (d.relabel j)
    first (goal.relabel j)
  intro γ k Ξ result stay right
  let m := k ∘ j
  have keep : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (retain f mem)
  have initial := renameInto left k Ξ stay
  simp only [matrixPassRename,Term.relabel_relabel] at initial
  simp only [Term.relabel_relabel] at right
  rw [formulaRelabelComposition]
  exact use γ m Ξ (first.relabel k) result keep initial right

set_option maxHeartbeats 740000 in
theorem exact_OpenMatrixInterchangeChild : OpenMatrixInterchangeChild := by
  intro term F G J L B α Γ raw child a b c e af bf cf ef d goal smaller earlier policy use
  apply twoPass term F G a b af bf d child goal
  intro β j Δ li lo retain left1 left2
  apply twoPass term J L (c.relabel j) (e.relabel j) (cf.relabel j) (ef.relabel j) (d.relabel j)
    (child.relabel j) (goal.relabel j)
  intro γ k Ξ ri ro stay right1 right2
  let m := k ∘ j
  have keep : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (retain f mem)
  have first := renameInto left1 k Ξ stay
  have second := renameInto left2 k Ξ stay
  have bounds := renameInto policy m Ξ keep
  have before := renameInto earlier m Ξ keep
  have belowChild := renameInto smaller m Ξ keep
  simp only [matrixPassRename,Term.relabel_relabel] at first second
  simp only [Term.relabel_relabel] at right1 right2
  simp only [interchangeBoundRename] at bounds
  simp only [interchangeBelowRename] at before
  simp only [orderRename] at belowChild
  have atRaw : D B Ξ (interchangeAt F G J L (child.relabel m)) :=
    exact_InterchangeEarlier F G J L (raw.relabel m) (child.relabel m) belowChild before
  have data : MatrixInterchangeReports term F G J L B Ξ (child.relabel m)
      (a.relabel m) (b.relabel m) (c.relabel m) (e.relabel m)
      (af.relabel m) (bf.relabel m) (cf.relabel m) (ef.relabel m) (d.relabel m)
      (li.relabel k) (lo.relabel k) ri ro := ⟨first,second,right1,right2⟩
  have same := exact_InterchangeRowCompare term F G J L (child.relabel m)
    (a.relabel m) (b.relabel m) (c.relabel m) (e.relabel m)
    (af.relabel m) (bf.relabel m) (cf.relabel m) (ef.relabel m) (d.relabel m)
    (li.relabel k) (lo.relabel k) ri ro atRaw bounds data
  rw [formulaRelabelComposition]
  exact use γ m Ξ (li.relabel k) (lo.relabel k) ri ro keep data same

#print axioms exact_OpenMatrixPassCases
#print axioms exact_MatrixPassUnderBinder
#print axioms exact_InterchangeColumnApply
#print axioms exact_InterchangeRowCompare
#print axioms exact_OpenMatrixInterchangeChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
