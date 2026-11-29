module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsPhysicalBetaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSelectedBetaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsShiftArgsOneProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

/-! Frozen target SHA-256 53202051528c539d0a1ab99181ffbf5b1634ddce38139b166e0b62f9386fb464. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsPhysicalBetaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1 (exact_OpenRawZeroShift)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1 (FAbsBetaInputs)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1 (guardedLambdaBetaObserver)
open Paper16AccessibilityMilestoneSharedExchangeFAbsShiftArgsOneProofV1 (exact_OpenFAbsShiftArgsOneIntro)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsPhysicalBetaTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedFAbsSelectedBetaProofV1 (exact_OpenFAbsSelectedBetaResult)

theorem exact_OpenFAbsPhysicalBetaSelected : OpenFAbsPhysicalBetaSelected := by
  intro V₀ TV H L B α Γ ctx q r f dom cod label bs es raisedBs raisedEs fullEs arg old lifted whole binder selected
    goal Va U parts sourceSyntax argumentSyntax bodySyntax report use
  let source := numberedTerm f (rawCons dom cod) (suc label) bs es
  let fn := fAbsLambdaTerm f dom cod label raisedBs fullEs
  have shape : D B Γ (eqn q source) := parts.source
  have live : D B Γ (unary Va (suc z) source) :=
    headTransport Va (suc z) q source Fin.elim0 shape sourceSyntax
  have zero := exact_OpenRawZeroShift V₀ TV source live
  have baseShift := exact_OpenFAbsShiftArgsOneIntro B α Γ bs raisedBs parts.shiftBase
  have extrasShift := exact_OpenFAbsShiftArgsOneIntro B α Γ es raisedEs parts.shiftExtras
  have input : FAbsBetaInputs Va B Γ f (rawCons dom cod) dom cod label bs es raisedBs raisedEs fullEs arg
      old lifted whole binder :=
    ⟨zero,baseShift,extrasShift,parts.sourceParse,parts.liftedParse,parts.wholeParse,parts.binder,parts.splice,
      argumentSyntax,bodySyntax⟩
  have same : D B Γ (observed (guardedLambdaBetaObserver U L) ctx dom cod arg fn (suc selected)) :=
    headTransport (guardedLambdaBetaObserver U L) (suc selected) r fn ![ctx,dom,cod,arg] parts.target report
  exact exact_OpenFAbsSelectedBetaResult Va H L B α Γ ctx f (rawCons dom cod) dom cod label bs es
    raisedBs raisedEs fullEs arg old lifted whole binder selected goal input same use

#print axioms exact_OpenFAbsPhysicalBetaSelected

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsPhysicalBetaProofV1
