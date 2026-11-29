module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen4533c3eaebd72b57d5f4f1fbc3aa6d0723975aa141df41e4f8c95eba965cdbe5. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1 (entriesBelowRename)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackProofV1 (exact_OpenBoundedRepack)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatCompareProofV1 (exact_OpenStatRepeatCountWeak)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatRepackCapTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenBoundedRepackAtCap : OpenBoundedRepackAtCap := by
  intro B α Γ code entryCap count raw total bound entries counted packed limit major
  apply programCases statRepeat ![count,entryCap] _
  intro β j Δ scan keep report
  rw [orderRename,sucRelabel]
  rw [binaryInputsRename] at report
  have e := renameInto entries j Δ keep
  rw [entriesBelowRename] at e
  have c := renameInto counted j Δ keep
  rw [unaryRename] at c
  have p := renameInto packed j Δ keep
  change NumberedWindowInternalLiteralRootDispatchOpenProof.D B Δ
    ((NumberedWindowInternalSparsePathEnvelopeTargets.unary
      NumberedWindowInternalFunctionalRawRepack.repack raw code).relabel j) at p
  rw [unaryRename] at p
  have l := renameInto limit j Δ keep
  simp only [orderRename,sucRelabel] at l
  have m := renameInto major j Δ keep
  simp only [programRename,binaryInputsRename] at m
  have small := exact_OpenBoundedRepack B β Δ (code.relabel j) (entryCap.relabel j)
    (count.relabel j) (raw.relabel j) scan e c p report
  have stretch := exact_OpenStatRepeatCountWeak B β Δ (count.relabel j) (total.relabel j)
    (entryCap.relabel j) scan (bound.relabel j) l report m
  exact weakTrans (raw.relabel j) scan (bound.relabel j) small stretch

theorem exact_OpenInsertedListRawCap : OpenInsertedListRawCap := by
  intro path B α Γ added mapped removed rowCap rows raw count scan total bound data limit major
  obtain ⟨data⟩ := data
  let rest := Derivation.conjunctionRight (Derivation.conjunctionRight
    (Derivation.conjunctionRight (Derivation.conjunctionRight data)))
  have repeated := Derivation.conjunctionLeft rest
  have small := Derivation.conjunctionRight rest
  have stretch := exact_OpenStatRepeatCountWeak B α Γ count total rowCap scan bound limit ⟨repeated⟩ major
  exact weakTrans raw scan bound ⟨small⟩ stretch
#print axioms exact_OpenBoundedRepackAtCap
#print axioms exact_OpenInsertedListRawCap
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1
