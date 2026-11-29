module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target 64f4eb28e0be714e0eae259115461f45339b234711990ff4c977af4354f88cef. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalControlGraphSupportProof (valueUnique emptyRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consValue)
open ID1Completion.InternalUnpairReverseBoundsProof (actualOriginalPairingCoordinateBounds)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1

theorem exact_OpenDenseConsBounds : OpenDenseConsBounds := by
  intro B α Γ n h t hn
  apply programCases ID1Completion.InternalPairing.pairing (Fin.cons h (Fin.cons t Fin.elim0)) _
  intro β j Δ p hj hp
  simp only [consTermRename,emptyRename] at hp
  have hn' := renameInto hn j Δ hj
  rw [consGraphRename] at hn'
  obtain ⟨he⟩ := valueUnique ID1Completion.InternalListCodec.consCode (n.relabel j) (suc p)
    (Fin.cons (h.relabel j) (Fin.cons (t.relabel j) Fin.elim0)) hn'
    (consValue p (h.relabel j) (t.relabel j) hp)
  obtain ⟨bounds⟩ := closedApply
    (actualOriginalPairingCoordinateBounds B β p (h.relabel j) (t.relabel j)) hp
  change D B Δ ((ltF h n).relabel j ⊓ (ltF t n).relabel j)
  rw [orderRename,orderRename]
  exact ⟨Derivation.conjunctionIntroduction
    (orderRight _ (symm he) (Derivation.conjunctionLeft bounds))
    (orderRight _ (symm he) (Derivation.conjunctionRight bounds))⟩
#print axioms exact_OpenDenseConsBounds
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1
