module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen target SHA-256 4ac6e628156e4ff9c5494bf26e967f67c8b832e254ca116e408ee3a0ecab2032. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatMasksProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1
  (physicalStatRankMask statRankAgreement statRankFrontLeaf)

attribute [local irreducible] programGraph

theorem exact_OpenMaskedTransparentStatLeaf : OpenMaskedTransparentStatLeaf := by
  intro S K V Decl old B α Γ q payload r reports
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let clear := transparentStatLeaf S K V Decl old
  have actual : D B Γ (bit (clear 4) xs) :=
    successorBranchIntro (transparentStatCheck S K V Decl) (old 4) (literal 3 1) (suc z) z
      xs reports.checked (literalGraph 1 xs)
  have shape : D B Γ (bit (statFrontLeaf clear 4) xs) :=
    conjunctionAccept _ _ xs actual (conjunctionAccept _ _ xs reports.shape reports.bags)
  have scanned : D B Γ (bit (statMarkFrontLeaf Decl (statFrontLeaf clear) 4) xs) :=
    conjunctionAccept _ _ xs shape reports.scan
  have mask : D B Γ (bit (physicalStatRankMask S K) xs) :=
    successorBranchIntro (copyRankSourceMember S K) (literal 3 1) (statRankAgreement S K)
      (suc z) z xs reports.sourceMember reports.rank
  exact conjunctionAccept _ _ xs scanned mask

#print axioms exact_OpenMaskedTransparentStatLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatMasksProofV1
