module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectActualReplayTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedImageProofV1

/-! Frozen actual target SHA-256 `e594cbaae2f2d7e44961d891b77cceadfcea6a12ae931346955f9f4a403c440e`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open ID1Completion.SourcePresentation (sourceBody)
open Paper16AccessibilityMilestoneSharedExchangeSelectActualReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1 (exact_OpenSelectPreparedDispatch)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedImageProofV1 (exact_OpenActualSelectPreparedImageAt)

theorem selectWitnessRename {α β : Type} (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) :=
  Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1.selectWitnessRename p j

theorem exact_OpenActualPreparedSelectMatrixReplay : OpenActualPreparedSelectMatrixReplay := by
  intro S K F Decl DA R TV HV fallback origin s P V Va Ann U Tg base baseM C Q leaves leaf old
    declaration headers A fuel attach
  exact exact_OpenSelectPreparedDispatch K Q A.raw (sourceBody A.presentation fuel)
    (exact_OpenActualSelectPreparedImageAt S K F Decl DA R TV HV fallback origin declaration headers A fuel attach)

#print axioms selectWitnessRename
#print axioms exact_OpenActualPreparedSelectMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedReplayProofV1
