module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTupleTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorPushProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteClassTransportProofV1

/-! Frozen target SHA-256 `225bf09ecb315a711168725ebc65c19ae6e03e82621f29badc8f9a06240289f1`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTupleProofV1

open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open Paper16AccessibilityMilestoneCommonTupleConstructorPushProofV1 (exact_ConstructorPushTuple)
open Paper16AccessibilityMilestoneSharedExchangeBoundProofV1 (exact_StructuralMemoPreservesBound)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationProofV1 (exact_LexicalStructuralExchangeCalibrated)
open Paper16AccessibilityMilestoneSharedExchangeLambdaProofV1 (exact_OpenStructuralMemoLambdaExchange)
open Paper16AccessibilityMilestoneSharedExchangeTupleTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)
open Paper16AccessibilityMilestoneStructuralStackExchangeConcreteClassTransportProofV1
  (exact_OpenActualJoinedStructuralNonAuxClassTransport)

set_option maxHeartbeats 500000 in
theorem exact_StructuralConstructorPushTuple : StructuralConstructorPushTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,
    oldLeafFit,each⟩ := exact_ConstructorPushTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,oldLeafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  have fit : ActualTermExchange s X :=
    exact_LexicalStructuralExchangeCalibrated s F Decl tv HV bound tvFit hvFit declFit annFit
  have observed : Preserves E boundObserver :=
    exact_StructuralMemoPreservesBound s Pex base Tg V tv baseM
  have lambdas : StructuralLambdaAt X E :=
    exact_OpenStructuralMemoLambdaExchange s Pex base Tg V tv baseM
  have classTransport : StructuralClassTransportAt Pex Va baseM Q L :=
    exact_OpenActualJoinedStructuralNonAuxClassTransport s Pex base Tg V tv fallback
  obtain ⟨vaFit,uFit,coveredFit,sealedFit,qFit,lFit,reverse,ends,stable,selected,guards,
    fresh,headered,noGround,stored0,stored1,stored3,placed,placedApp,A,rawFit,
    hP,hTv,hCv,hRaw,hL,hI,hApp,hGuard,eachA⟩ := each X fit
  refine ⟨fit,observed,lambdas,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    placed,placedApp,A,rawFit,hP,hTv,hCv,hRaw,hL,hI,hApp,hGuard,?_⟩
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,push⟩ := eachA c
  exact ⟨shape,ground,general,freshLeast,freshCarrier,push observed⟩

#print axioms exact_StructuralConstructorPushTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTupleProofV1
