module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualCaseTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualCaseProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open Paper16AccessibilityMilestoneCommonTupleContextualCaseTargetsV2
open Paper16AccessibilityMilestoneCommonTupleContextualOpeningProofV1 (exact_OpenOriginalContextualFrame)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductProofV2 (exact_ContextReductComputable)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (computableOn)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (computableRename)
open NumberedWindowArithmeticScalarTargets (fixed)
attribute [local irreducible] programGraph

set_option maxHeartbeats 1200000 in
theorem exact_OriginalContextualCaseFromFrames : OriginalContextualCaseFromFrames := by
  intro S K W A c P Co Qr C0 W0 C s L1 leaf Ann rawBase base rawT V T extrasFuel
    old Own slot bf leastEq rawEq typing downward installation comparison
  intro τ listed α Γ ctx ty q w r src dst reports facts nonroot
  apply exact_OpenOriginalContextualFrame S K W A c P Co Qr C0 W0 C s L1 leaf Ann rawBase base rawT V T
    installation.head leastEq rawEq τ α Γ ctx ty q w r src dst
    (computableOn A τ (addressTerm ctx ty dst)) reports facts nonroot
  intro tag head arity place kept β j Δ a child b kind stay edge source oldRaw witness fields pair read smaller own
  have accepted := comparison τ listed β Δ
    (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j)
    (src.relabel j) (dst.relabel j) tag head arity place kept a child b
    kind edge source oldRaw witness fields pair read smaller own
  have result := exact_ContextReductComputable S K W A c P Co slot bf extrasFuel τ listed
    typing downward installation.head installation.argument installation.base installation.extras installation.below
    β Δ (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j))
      (addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j))
    edge.targetCarrier edge.targetType source.arguments source.smaller accepted
  simpa only [computableOn,computableRename,renameAddress] using result

#print axioms exact_OriginalContextualCaseFromFrames
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualCaseProofV1
