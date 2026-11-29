module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The physical observation part of frozen StrictBetaColumnsTargetsV1
`047cd12af2d5bd693f8a5b206d52113a81525471981ff1e6f9c4a022dba269f5` has
no dependency on the installed paired-image adapter. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaObservationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof (exact_OpenLambdaRead)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1 (exact_KnownBetaArgumentObservation)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1 (exact_BetaObservationSwap)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1 (exact_OpenPositiveLambdaBetaGuard)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph

theorem exact_StrictPhysicalBetaObservation : StrictPhysicalBetaObservation := by
  intro U L B α Γ ctx dom cod arg f body image selected shape run
  have fields := exact_OpenLambdaRead (B := B) (Γ := Γ) dom body
  have head : D B Γ (programGraph (header 2 2) (suc z) ![f]) :=
    headTransport (header 2 2) (suc z) (lambdaTerm dom body) f Fin.elim0 (shape.map symm) fields.1
  have read : D B Γ (unary (field 1) body f) :=
    headTransport (field 1) body (lambdaTerm dom body) f Fin.elim0 (shape.map symm) fields.2.2
  have obs := (exact_BetaObservationSwap U L B α Γ f ctx dom cod arg (suc selected)).trans
    (exact_KnownBetaArgumentObservation U L B α Γ f ctx dom cod arg body image (suc selected) read run)
  have guard := exact_OpenPositiveLambdaBetaGuard U L B α Γ ctx dom cod arg f selected
  exact ⟨fun held => obs.mp (guard.mp held).2, fun least => guard.mpr ⟨head,obs.mpr least⟩⟩

#print axioms exact_StrictPhysicalBetaObservation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaObservationProofV1
