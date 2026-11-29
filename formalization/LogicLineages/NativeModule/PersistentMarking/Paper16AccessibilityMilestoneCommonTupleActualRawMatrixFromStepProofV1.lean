module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualRawMatrixReplayTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualRawMatrixStepTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionAtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualRawMatrixFromStepProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonContext)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1 (rawMatrixBefore rawMatrixOutput)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionAtProofV1
  (exact_ScopedRawMatrixFromStepAt rawMatrixOutputOpen)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneCommonTupleActualRawMatrixReplayTargetsV2
open Paper16AccessibilityMilestoneCommonTupleActualRawMatrixStepTargetsV2
attribute [local irreducible] programGraph

set_option maxHeartbeats 1200000 in
theorem exact_ActualRawMatrixFromStep (step : OpenActualRawMatrixStep) : OpenActualRawMatrixReplay := by
  intro S K A F Decl DA R TV HV fallback originLeaf s P Tg base V Va Ann H M Pex X
    baseM C Q Base L U cv i Qc copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old
    declaration headers ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot statRoot
    fuel strict α Γ arg depth src dst ty q w r left right parsed goal B context destination mode tape use
  have actualStep := step S K A F Decl DA R TV HV fallback originLeaf declaration headers
    ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot statRoot fuel strict
  have run (dom name : OTerm α)
      (modeReport : D B Γ (if strict then eqn arg (namedTerm 0 dom name) else eqn z z)) :
      D B Γ (rawMatrixOutput strict A.raw dst ty left right) := by
    let v : Fin 12 → OTerm α := ![arg,dom,name,depth,src,dst,ty,q,r,left,right,parsed]
    have facts : D B Γ (rawMatrixBefore Va (singletonContext P) Q M A.raw strict w v) :=
      andI modeReport (andI tape.argument (andI context (andI destination
        (andI tape.source (andI tape.sourceWindow (andI tape.leftColumn
          (andI tape.rightColumn (andI tape.leftWindow tape.rightWindow))))))))
    exact exact_ScopedRawMatrixFromStepAt Va (singletonContext P) Q M A.raw strict actualStep w v facts
  cases strict with
  | false =>
    exact rawMatrixOutputOpen false A.raw dst ty left right goal (run z z ⟨refl z⟩) use
  | true =>
    obtain ⟨dom,name,atom⟩ := mode
    exact rawMatrixOutputOpen true A.raw dst ty left right goal (run dom name atom) use
#print axioms exact_ActualRawMatrixFromStep
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualRawMatrixFromStepProofV1
