module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! Keep the physical mapper's raw head and actual recursive membership. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (outputTransport headTransport projectionValue valueUnique programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1 (exact_ScratchMemberConsCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

theorem exact_PrependMappedMemberCases : PrependMappedMemberCases := by
  intro L types B α Γ ctx rawHead tailScratch out a emitted member
  let p := slotAddress L types
  let put : Program 3 := .composition consCode ![p,.projection 1]
  let xs : Fin 3 → OTerm α := ![rawHead,tailScratch,ctx]
  let goal := programGraph (childAddress L types) a ![ctx,rawHead] ⊔ memberGraph tailScratch a
  apply optionGraphCases p xs goal
  · intro β j Δ keep zero
    let h := rawHead.relabel j
    let t := tailScratch.relabel j
    let c := ctx.relabel j
    let o := out.relabel j
    let m := a.relabel j
    let tape : Fin 3 → OTerm β := ![h,t,c]
    simp only [xs,tripleInputsRename] at zero
    have actual := renameInto emitted j Δ keep
    simp only [programRename,tripleInputsRename] at actual
    have present := renameInto member j Δ keep
    rw [graphRename] at present
    have kept := zeroBranchElim p (.projection 1) put o tape zero actual
    have same := valueUnique (.projection 1) o t tape kept (projectionValue 1 tape)
    obtain ⟨still⟩ := headTransport scratchMember (suc z) o t ![m] same present
    change Nonempty (Derivation B Δ
      ((programGraph (childAddress L types) a ![ctx,rawHead]).relabel j ⊔ (memberGraph tailScratch a).relabel j))
    rw [programRename,binaryInputsRename,graphRename]
    exact ⟨orRight still⟩
  · intro β j Δ k keep nonzero
    let h := rawHead.relabel j
    let t := tailScratch.relabel j
    let c := ctx.relabel j
    let o := out.relabel j
    let m := a.relabel j
    let tape : Fin 3 → OTerm β := ![h,t,c]
    simp only [xs,tripleInputsRename] at nonzero
    have actual := renameInto emitted j Δ keep
    simp only [programRename,tripleInputsRename] at actual
    have present := renameInto member j Δ keep
    rw [graphRename] at present
    have filled := successorBranchElim p (.projection 1) put o k tape nonzero actual
    have cell : Nonempty (Derivation B Δ (consGraph o (suc k) t)) := by
      apply compositionRecover consCode ![p,.projection 1] o tape ![suc k,t] filled
      intro i
      exact Fin.cases nonzero (Fin.cases (projectionValue 1 tape) (fun j => Fin.elim0 j)) i
    have chosen : Nonempty (Derivation B Δ (programGraph (childAddress L types) (suc k) ![c,h])) := by
      apply compositionRecover (childAddress L types) ![.projection 2,.projection 0]
        (suc k) tape ![c,h] nonzero
      intro i
      exact Fin.cases (projectionValue 2 tape) (Fin.cases (projectionValue 0 tape) (fun j => Fin.elim0 j)) i
    have casesAt := exact_ScratchMemberConsCases B β Δ o (suc k) t m cell present
    change Nonempty (Derivation B Δ
      ((programGraph (childAddress L types) a ![ctx,rawHead]).relabel j ⊔ (memberGraph tailScratch a).relabel j))
    rw [programRename,binaryInputsRename,graphRename]
    apply stationaryCases casesAt
    · have identified : Nonempty (Derivation B (eqn (suc k) m :: Δ) (eqn (suc k) m)) := hyp
      obtain ⟨hit⟩ := outputTransport (childAddress L types) (suc k) m ![c,h] identified (wk chosen)
      exact ⟨orLeft hit⟩
    · exact ⟨orRight (Derivation.hypothesis List.mem_cons_self)⟩

#print axioms exact_PrependMappedMemberCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberProofV1
