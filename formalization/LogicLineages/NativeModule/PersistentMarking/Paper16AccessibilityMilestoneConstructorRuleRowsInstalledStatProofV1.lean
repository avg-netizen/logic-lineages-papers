module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledStatTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledStatProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (eitherAcceptLeft)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayProofV1 (exact_OpenCanonicalBaseReplay)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductProofV2 (exact_ContextReductComputable)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
  (canonicalBaseStep canonicalExtrasStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1 (OpenPositiveImplication)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectProofV1 (endpointFromLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledStatTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1 (exact_SelectScopeFromCallbacks)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathProofV1 (exact_UpgradedStatChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

attribute [local irreducible] programGraph

theorem exact_InstalledStatReduct : InstalledStatReduct := by
  intro S K W A c P Q C W₀ oldRaw ef τ slot bf oldPath test listed typing downward
    headEq argEq baseEq extrasEq belowEq rawEq α Γ ctx ty q w r src dst payload x y
    context type raw before after root frame shape carrier typed arguments smaller
  let B := sourceBody A.presentation c
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let types := K.map encodeTy
  let old := dCore A.scalar oldPath permutation
  let new := dCore A.scalar A.path permutation
  let check := canonicalBaseStep old A.scalar slot types Q bf
  rw [rawEq] at raw
  have scope := exact_SelectScopeFromCallbacks A.contextGuard A.typeGuard xs context type
  have selected := exact_RawRootAtFromReports 4 1 B α Γ ctx ty q w r payload root frame shape
  have accepted := ((exact_StatRawOpen A.contextGuard A.typeGuard test oldRaw B α Γ xs).1 raw).2 scope selected
  have comparison : D A.presentation c Γ (Accepted check y x) := by
    apply compositionRecover check ![endpointAddress A.least 4,endpointAddress A.least 2]
      (suc z) xs ![y,x] accepted
    intro k
    exact Fin.cases (endpointFromLeast A.least 4 xs dst after)
      (Fin.cases (endpointFromLeast A.least 2 xs src before) (fun i => Fin.elim0 i)) k
  have replay : OpenPositiveImplication oldPath A.path := by
    rw [InstalledWindow.path,rawEq]
    exact exact_UpgradedStatChildPath A.scalar A.contextGuard A.typeGuard oldRaw test A.least
  have tested := exact_OpenCanonicalBaseReplay oldPath A.path A.scalar permutation bf slot types Q
    replay B α Γ y x comparison
  exact exact_ContextReductComputable S K W A c P Q slot bf ef τ listed typing downward
    headEq argEq baseEq extrasEq belowEq α Γ x y carrier typed arguments smaller
    (eitherAcceptLeft (canonicalBaseStep new A.scalar slot types Q bf)
      (canonicalExtrasStep new A.scalar slot types Q ef) tested)

#print axioms exact_InstalledStatReduct

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledStatProofV1
