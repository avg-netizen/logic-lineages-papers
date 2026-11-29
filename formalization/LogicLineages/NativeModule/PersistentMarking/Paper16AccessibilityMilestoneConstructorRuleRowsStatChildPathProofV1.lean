module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayProofV1 (exact_OpenPathReplay)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1

attribute [local irreducible] programGraph

theorem exact_UpgradedNonStatRaw : UpgradedNonStatRaw := by
  intro cv tv old test B α Γ xs accepted
  let trigger := rawRootAt 4 1
  apply optionGraphCases trigger xs _
  · intro β j Δ keep zero
    simp only [programRename,sucRelabel,zRelabel]
    let tape := fun k => (xs k).relabel j
    have held := renameInto accepted j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at held
    have raw := zeroBranchElim trigger old (constantZero 5) (suc z) tape zero held
    exact (exact_StatRawOpen cv tv test old B β Δ tape).2 raw (Or.inl zero)
  · intro β j Δ pred keep live
    have held := renameInto accepted j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at held
    let tape := fun k => (xs k).relabel j
    have bad := successorBranchElim trigger old (constantZero 5) (suc z) pred tape live held
    obtain ⟨e⟩ := valueUnique (constantZero 5) (suc z) z tape bad (constantZeroValue tape)
    exact ⟨Derivation.explosion (sucNeZeroApply e)⟩

theorem exact_UpgradedStatChildPath : UpgradedStatChildPath := by
  intro i cv tv old test L
  exact exact_OpenPathReplay (nonStatRaw old) _ i cv tv L (exact_UpgradedNonStatRaw cv tv old test)

#print axioms exact_UpgradedNonStatRaw
#print axioms exact_UpgradedStatChildPath

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathProofV1
