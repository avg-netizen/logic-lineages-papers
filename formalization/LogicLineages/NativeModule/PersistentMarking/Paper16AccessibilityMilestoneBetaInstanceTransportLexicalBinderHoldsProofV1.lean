module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayReportProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderHoldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayScopeProofV1 (exact_LexicalReplayAtUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayReportProofV1 (exact_OpenDischargedHolds)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayProofV1 (exact_OpenLexicalReplay)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1

theorem exact_OpenLexicalBinderHolds : OpenLexicalBinderHolds := by
  intro B α Γ old binder ctx need run
  have rule := exact_LexicalReplayAtUse old ![binder,ctx] (exact_OpenLexicalReplay B α Γ old)
  have report := exact_OpenDischargedHolds B α Γ old binder ctx need run
  constructor
  · intro first
    obtain ⟨f⟩ := andLeft rule
    obtain ⟨h⟩ := first
    exact report.1 ⟨Derivation.implicationElimination f h⟩
  · intro second
    obtain ⟨f⟩ := andRight rule
    obtain ⟨h⟩ := report.2 second
    exact ⟨Derivation.implicationElimination f h⟩

#print axioms exact_OpenLexicalBinderHolds

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderHoldsProofV1
