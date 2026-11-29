module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayWrappedRootTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatMasksProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 164f96e321b3394b79514dbb529df994011889b376d9086487c04eef2a4965c9. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayWrappedRootProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayWrappedRootTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatTypedRootProofV1 (exact_OpenStatTypedRootReports)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatMasksProofV1
  (exact_OpenMaskedTransparentStatLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatOpenProofV1 (exact_OpenTransparentStatChecked)

attribute [local irreducible] programGraph typedStrictDualRaw

theorem exact_OpenStatReplayWrappedRoot : OpenStatReplayWrappedRoot := by
  intro S K s C Ann V Decl rawT T U rawBase base leaves origin wrapped leaf old same
    B reattach α Γ ctx ty q r f ann label bs es g args kept removed added src dst ks rs ads left right
    sourceRank targetRank part payload endpoints shape memberQ memberR decl rankQ rankR ranks
    parseK parseR parseA reads bags scan
  have actual := exact_OpenTransparentStatChecked S K V Decl B α Γ q payload r
    f ann label bs es g args part kept removed added src dst ks rs ads left right sourceRank targetRank
    shape endpoints.sourceSyntax endpoints.targetSyntax memberQ memberR decl rankQ rankR ranks
    parseK parseR parseA reads bags scan
  have before : D B Γ (bit (leaves 4) ![q,payload,r]) := by
    rw [same]
    exact exact_OpenMaskedTransparentStatLeaf S K V Decl origin B α Γ q payload r actual
  have made := exact_OpenStatTypedRootReports C s Ann V rawT T U rawBase base leaves B α Γ
    ctx ty q r f ann label bs es kept removed added shape.numbered before endpoints
  exact reattach α Γ ctx ty q (rootWitnessTerm payload) r payload part made.raw
    ⟨refl _⟩ made.slot shape.wrapper made.guard made.leaf

#print axioms exact_OpenStatReplayWrappedRoot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayWrappedRootProofV1
