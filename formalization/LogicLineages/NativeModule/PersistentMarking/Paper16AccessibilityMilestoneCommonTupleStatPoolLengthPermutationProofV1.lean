module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthFoldProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen d8a8fdc34eba9f059f74aab8a3e9b7bf03734e8a30db47fdb608b897034a1f42.
Physical original permutation preserves original poolLength by its checked generic weighted fold. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthPermutationProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalUnpair (left)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthFoldProofV1 (exact_OpenPoolLengthUnitFold)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationProofV1 (exact_OpenDenseWeightedPermutation)
attribute [local irreducible] programGraph

theorem exact_OpenPoolLengthPermutation : OpenPoolLengthPermutation := by
  intro B α Γ source target l r perm sourceCount targetCount
  apply programCases unitFold ![source] _
  intro β j Δ sourceFold keep sourceReport
  rw [eqnRelabel]
  have p := renameInto perm j Δ keep
  simp only [ID1Completion.InternalControlGraphSupportProof.programRename,binaryInputsRename,sucRelabel,zRelabel] at p
  have sl := renameInto sourceCount j Δ keep
  have tr := renameInto targetCount j Δ keep
  rw [unaryRename] at sl tr
  simp only [unaryInputsRename] at sourceReport
  change NumberedWindowInternalLiteralRootDispatchOpenProof.D B Δ
    (unary unitFold sourceFold (source.relabel j)) at sourceReport
  apply programCases unitFold ![target.relabel j] _
  intro γ k Ω targetFold stay targetReport
  rw [eqnRelabel]
  have p' := renameInto p k Ω stay
  simp only [ID1Completion.InternalControlGraphSupportProof.programRename,binaryInputsRename,sucRelabel,zRelabel] at p'
  have sl' := renameInto sl k Ω stay
  have tr' := renameInto tr k Ω stay
  have sf := renameInto sourceReport k Ω stay
  rw [unaryRename] at sl' tr' sf
  simp only [unaryInputsRename] at targetReport
  change NumberedWindowInternalLiteralRootDispatchOpenProof.D B Ω
    (unary unitFold targetFold ((target.relabel j).relabel k)) at targetReport
  have sameFold := exact_OpenDenseWeightedPermutation unitWeight B γ Ω
    ((source.relabel j).relabel k) ((target.relabel j).relabel k)
    (sourceFold.relabel k) targetFold p' sf targetReport
  have lc := exact_OpenPoolLengthUnitFold B γ Ω ((source.relabel j).relabel k)
    ((l.relabel j).relabel k) (sourceFold.relabel k) sl' sf
  have rc := exact_OpenPoolLengthUnitFold B γ Ω ((target.relabel j).relabel k)
    ((r.relabel j).relabel k) targetFold tr' targetReport
  have lc' := headTransport left ((l.relabel j).relabel k) (sourceFold.relabel k) targetFold
    Fin.elim0 sameFold lc
  exact valueUnique left ((l.relabel j).relabel k) ((r.relabel j).relabel k) ![targetFold] lc' rc
#print axioms exact_OpenPoolLengthPermutation
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthPermutationProofV1
