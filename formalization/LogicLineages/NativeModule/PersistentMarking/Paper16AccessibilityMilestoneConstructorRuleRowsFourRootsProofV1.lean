module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelProofV2 (exact_CanonicalLabelsFromRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductProofV1 (exact_CopyReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectProofV1 (endpointFromLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1 (exact_LabelReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1 (exact_ScopedLabelRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1 (exact_ScopedRuleRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1 (scopedRuleRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
  (exact_SelectScopeFromCallbacks exact_SelectRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductProofV2 (exact_SelectReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)

theorem exact_FourConstructorRootReducts : FourConstructorRootReducts := by
  intro S K W A c P Q G rawOriginal bf ef τ closed listed headEq argumentEq belowEq rawEq
    α Γ ctx ty q w r src dst xs x y typeCode context type raw before after targetCarrier targetType
    sourceArgs smaller rule
  let B := sourceBody A.presentation c
  let cv := A.contextGuard
  let tv := A.typeGuard
  let i := A.scalar
  let L := A.least
  let types := K.map encodeTy
  let H := chosenH A.probes W
  let copyCheck := canonicalCopy i G types Q
  let copied := scopedRuleRaw cv tv L copyCheck 3 0 rawOriginal
  let labelled := scopedLabelRaw cv tv i L G types Q copied
  let selectCheck := compiledSelect i L G K Q H
  rw [rawEq] at raw
  have both := (exact_SelectRawOpen cv tv selectCheck labelled B α Γ xs).1 raw
  have reports := exact_ScopedLabelRawOpen cv tv i L G types Q copied B α Γ ctx ty q w r both.1
  have marks := exact_CanonicalLabelsFromRaw i L G types Q copied B α Γ ctx ty q w r src dst
    (reports.2 context type) before after
  rcases rule with marking | lowering | selection | copying
  · exact exact_LabelReductFromCanonicalGate S K W A c P Q G bf ef τ listed headEq argumentEq belowEq
      α Γ y x targetCarrier targetType sourceArgs smaller (Or.inl (marks.2.1 marking))
  · exact exact_LabelReductFromCanonicalGate S K W A c P Q G bf ef τ listed headEq argumentEq belowEq
      α Γ y x targetCarrier targetType sourceArgs smaller (Or.inr (marks.2.2 lowering))
  · have scope := exact_SelectScopeFromCallbacks cv tv xs context type
    exact exact_SelectReductFromCanonicalGate S K W A c P Q G bf ef τ closed listed headEq argumentEq
      belowEq α Γ xs x y typeCode (endpointFromLeast L 2 xs src before) (endpointFromLeast L 4 xs dst after)
      sourceArgs smaller (both.2 scope selection)
  · have checked := (exact_ScopedRuleRawOpen cv tv L copyCheck 3 0 rawOriginal B α Γ ctx ty q w r
      src dst reports.1).2 context type before after copying
    exact exact_CopyReductFromCanonicalGate S K W A c P Q G bf ef τ listed headEq argumentEq belowEq
      α Γ y x targetCarrier targetType sourceArgs smaller checked

#print axioms exact_FourConstructorRootReducts

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsProofV1
