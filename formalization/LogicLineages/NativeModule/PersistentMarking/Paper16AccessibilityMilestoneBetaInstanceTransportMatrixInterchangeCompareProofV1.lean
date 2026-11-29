module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1 (matrixPassRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareTargetsV1

attribute [local irreducible] programGraph

theorem exact_MatrixPassRetape : MatrixPassRetape := by
  intro term F B α Γ input base depth raw moved out equal report
  let d := OrdinaryArithmetic.addTerm base depth
  have move (P : Program 3) (value : OTerm α)
      (held : D B Γ (programGraph P value ![input,d,raw])) :
      D B Γ (programGraph P value ![input,d,moved]) :=
    inputsTransport P value ![input,d,raw] ![input,d,moved]
      (fun i => Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl d⟩ (Fin.cases equal (fun j => Fin.elim0 j))) i) held
  cases term
  · exact move (matrixArgumentValue F) out report
  · exact move (singletonMatrixValue F) (suc out) report

theorem exact_MatrixPassUnique : MatrixPassUnique := by
  intro term F B α Γ input base depth raw x y first second
  let d := OrdinaryArithmetic.addTerm base depth
  cases term
  · exact valueUnique (matrixArgumentValue F) x y ![input,d,raw] first second
  · exact (valueUnique (singletonMatrixValue F) (suc x) (suc y) ![input,d,raw] first second).map cancelSuc

theorem exact_MatrixInterchangeCompare : MatrixInterchangeCompare := by
  intro term F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro cli clo cri cro actual computed equal
  have leftMid := exact_MatrixPassUnique term F B α Γ a af d raw li cli actual.leftInner computed.leftInner
  have rightMid := exact_MatrixPassUnique term J B α Γ c cf d raw ri cri actual.rightInner computed.rightInner
  have leftAt := exact_MatrixPassRetape term G B α Γ b bf d li cli lo leftMid actual.leftOuter
  have rightAt := exact_MatrixPassRetape term L B α Γ e ef d ri cri ro rightMid actual.rightOuter
  obtain ⟨left⟩ := exact_MatrixPassUnique term G B α Γ b bf d cli lo clo leftAt computed.leftOuter
  obtain ⟨right⟩ := exact_MatrixPassUnique term L B α Γ e ef d cri cro ro computed.rightOuter rightAt
  exact equal.map (fun middle => trans left (trans middle right))

theorem matrixInterchangeReportsRename {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)}
    (term : Bool) (F G J L : Program 3) (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (source : MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d li lo ri ro) :
    MatrixInterchangeReports term F G J L B Δ (raw.relabel j)
      (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
      (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) (d.relabel j)
      (li.relabel j) (lo.relabel j) (ri.relabel j) (ro.relabel j) := by
  have l₁ := renameInto source.leftInner j Δ keep
  have l₂ := renameInto source.leftOuter j Δ keep
  have r₁ := renameInto source.rightInner j Δ keep
  have r₂ := renameInto source.rightOuter j Δ keep
  simp only [matrixPassRename] at l₁ l₂ r₁ r₂
  exact ⟨l₁,l₂,r₁,r₂⟩

#print axioms exact_MatrixPassRetape
#print axioms exact_MatrixPassUnique
#print axioms exact_MatrixInterchangeCompare
#print axioms matrixInterchangeReportsRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
