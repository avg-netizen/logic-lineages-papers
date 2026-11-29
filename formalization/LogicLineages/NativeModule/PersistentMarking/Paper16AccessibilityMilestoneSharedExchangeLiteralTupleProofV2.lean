module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLiteralTupleTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTupleProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaAtomProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteClassTransportProofV1

/-! Frozen target SHA-256 `e862ca629b2df284a3e479cab83a8b9b9d0f40e2da5b762356f0a8bc3617f425`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLiteralTupleProofV2

open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV2 (AtomicBody lambdaAtomObserver)
open Paper16AccessibilityMilestoneSharedExchangeBoundProofV1 (exact_StructuralMemoPreservesBound)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationProofV1 (exact_LexicalStructuralExchangeCalibrated)
open Paper16AccessibilityMilestoneSharedExchangeLambdaAtomProofV2 (exact_StructuralMemoPreservesLambdaAtom)
open Paper16AccessibilityMilestoneSharedExchangeLambdaProofV1 (exact_OpenStructuralMemoLambdaExchange)
open Paper16AccessibilityMilestoneSharedExchangeLiteralTupleTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeTupleTargetsV1 (StructuralClassTransportAt StructuralLambdaAt)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)
open Paper16AccessibilityMilestoneStructuralStackExchangeConcreteClassTransportProofV1
  (exact_OpenActualJoinedStructuralNonAuxClassTransport)
open Paper16AccessibilityMilestoneWrappedJoinedTupleProofV1 (exact_LiteralConstructorTuple)

set_option maxHeartbeats 550000 in
theorem exact_StructuralLiteralConstructorTuple : StructuralLiteralConstructorTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,
    oldLeafFit,each⟩ := exact_LiteralConstructorTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,oldLeafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  have fit : ActualTermExchange s X :=
    exact_LexicalStructuralExchangeCalibrated s F Decl tv HV bound tvFit hvFit declFit annFit
  have observed : Preserves E boundObserver :=
    exact_StructuralMemoPreservesBound s Pex base Tg V tv baseM
  have lambdas : StructuralLambdaAt X E :=
    exact_OpenStructuralMemoLambdaExchange s Pex base Tg V tv baseM
  have atoms (atom : AtomicBody) : Preserves E (lambdaAtomObserver atom) :=
    exact_StructuralMemoPreservesLambdaAtom s atom Pex base Tg V tv baseM
  have classTransport : StructuralClassTransportAt Pex Va baseM Q L :=
    exact_OpenActualJoinedStructuralNonAuxClassTransport s Pex base Tg V tv fallback
  obtain ⟨vaFit,uFit,coveredFit,sealedFit,qFit,lFit,reverse,ends,stable,selected,guards,
    fresh,headered,noGround,stored0,stored1,stored3,seedPlaced,placedApp,A,rawFit,
    hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,eachA⟩ := each X fit
  refine ⟨fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,?_⟩
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,push⟩ := eachA c
  exact ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,push observed⟩

#print axioms exact_StructuralLiteralConstructorTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLiteralTupleProofV2
