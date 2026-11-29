module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRecipeRootTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRecipeRootProofV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open Paper16AccessibilityMilestoneCommonTupleStatRecipeRootTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2 (exact_OpenCommonStatReattachment)
open Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1 (exact_OpenStatRankLeafThroughHead)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2 (StatPhysicalLeafRead)
attribute [local irreducible]
  Paper16AccessibilityMilestoneConstructorStepExtTargetsV1.constructorExt
  Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1.typedStrictDualRaw
attribute [local irreducible] ID1Completion.InternalControlGraph.programGraph
set_option Elab.async false in
set_option maxHeartbeats 1200000 in
theorem exact_OpenStatRecipeRoot : OpenStatRecipeRoot := by
  intro S K F Decl DA R TV HV fallback origin Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    ranked fabs select leaves leaf old middle path wrapped declFit headered tvFit guards ownMark ownLower
    B α Γ ctx ty q w r payload part original envelope frame packing guard held
  have mark : leaves 0 = forwardLabelLeaf Va Decl origin 0 := by
    calc
      leaves 0 = origin 0 := by
        simp only [leaves,copyFrontLeaf,selectFrontLeaf,select,guardedTransparentSelectLeaf,
          fabs,transparentFAbsLeaf,ranked,statRankFrontLeaf,statMarkFrontLeaf,statFrontLeaf,
          if_neg (show (0 : Nat) ≠ 3 by decide),if_neg (show (0 : Nat) ≠ 2 by decide),
          if_neg (show (0 : Nat) ≠ 5 by decide),if_neg (show (0 : Nat) ≠ 4 by decide)]
      _ = forwardLabelLeaf Va Decl origin 0 := ownMark
  have lower : leaves 1 = forwardLabelLeaf Va Decl origin 1 := by
    calc
      leaves 1 = origin 1 := by
        simp only [leaves,copyFrontLeaf,selectFrontLeaf,select,guardedTransparentSelectLeaf,
          fabs,transparentFAbsLeaf,ranked,statRankFrontLeaf,statMarkFrontLeaf,statFrontLeaf,
          if_neg (show (1 : Nat) ≠ 3 by decide),if_neg (show (1 : Nat) ≠ 2 by decide),
          if_neg (show (1 : Nat) ≠ 5 by decide),if_neg (show (1 : Nat) ≠ 4 by decide)]
      _ = forwardLabelLeaf Va Decl origin 1 := ownLower
  have read : StatPhysicalLeafRead leaf ranked :=
    exact_OpenStatRankLeafThroughHead S K Va (annType F Decl) Decl U origin
  have paid := exact_OpenCommonStatReattachment S K F Decl DA R TV HV fallback origin leaves Hraw
    declFit headered tvFit guards mark lower read
  exact paid B α Γ ctx ty q w r payload part original envelope frame packing guard held
#print axioms exact_OpenStatRecipeRoot
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRecipeRootProofV2
