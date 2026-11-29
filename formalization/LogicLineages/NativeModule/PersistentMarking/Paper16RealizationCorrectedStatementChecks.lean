module

public import LogicLineages.NativeModule.PersistentMarking.Paper16RealizationDirectionTargets
import LogicLineages.NativeModule.PersistentMarking.NativeRealizationCompleteProof

/-! Exact check against the existing frozen backward-realization target, for the
28 November 2026 manuscript direction correction. The other closure clauses and
the complete typed-lambda fragment are retained through FullRealization. -/

public section

namespace LogicLineages.PersistentMarking.Paper16RealizationCorrectedStatementChecks

theorem exact_CorrectedRealization : Paper16RealizationDirectionTargets.BackwardRealization :=
  NativeRealizationComplete.exact_FullRealization

#print axioms exact_CorrectedRealization

end LogicLineages.PersistentMarking.Paper16RealizationCorrectedStatementChecks
