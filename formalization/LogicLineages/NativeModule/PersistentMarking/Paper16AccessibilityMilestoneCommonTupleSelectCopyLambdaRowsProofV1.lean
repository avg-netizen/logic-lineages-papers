module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyLambdaRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleScopedInstLambdaActualProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsProofV1

/-! Frozen target SHA-256 `92d9250f3f505b78ea06d0116daa3e973ba91829009a131853634ac34257862b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyLambdaRowsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneCommonTupleScopedInstLambdaActualProofV1 (exact_OpenScopedInstLambdaActual)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsProofV1 (exact_SelectCopyHeadRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyLambdaRowsTargetsV1 (SelectCopyLambdaRowsTuple)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeScopedInstLambdaTargetsV1 (ScopedInstLambdaAt)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)

set_option maxHeartbeats 1250000 in
theorem exact_SelectCopyLambdaRowsTuple : SelectCopyLambdaRowsTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_SelectCopyHeadRowsTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,?_⟩
  intro selectedLeaf oldLeaf
  obtain ⟨leafFit,each⟩ := each
  refine ⟨leafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  obtain ⟨fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,eachA⟩ := each
  refine ⟨fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,?_⟩
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,
    stepBound,stepLambda,push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,
    applicationRow,headRow,selectRoot,caseRows⟩ := eachA c
  let P := admittedStack A.scalar A.contextGuard A.least
    (stackMatrixFrameSeed (shiftHitLiterals Va (matrixShiftHit Va))) constructorHead
    (constructorArgument A.scalar (guardedChildLeast Q A.least) (K.map NumberedWindowArithmeticTyCode.encodeTy))
  have lambdaRow : ScopedInstLambdaAt A (packedLeastOn C E s) U c P :=
    exact_OpenScopedInstLambdaActual S K F Decl DA R tv HV fallback declFit headered
      A c hI hL hCv hTv shape typing
  exact ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,
    stepBound,stepLambda,push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,
    applicationRow,headRow,lambdaRow,selectRoot,caseRows⟩

#print axioms exact_SelectCopyLambdaRowsTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyLambdaRowsProofV1
