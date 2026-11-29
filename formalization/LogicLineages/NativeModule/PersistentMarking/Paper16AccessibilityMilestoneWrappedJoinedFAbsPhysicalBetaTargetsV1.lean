module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

/-! Rebuild the original literal beta inputs from one actual FAbs frame. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsPhysicalBetaTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1 (FAbsBetaInputs)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1 (guardedLambdaBetaObserver)

open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1 (FAbsPhysicalImage)

def OpenFAbsPhysicalBetaSelected : Prop :=
  ∀ (V₀ TV : Program 1) (H : Program 2) (L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α))
    (ctx q r f dom cod label bs es raisedBs raisedEs fullEs arg old lifted whole binder selected : OTerm α)
    (goal : Formula α),
    let Va := unitAuxSyntax (zeroShiftSyntax V₀ TV) TV
    let U := matrixBetaAt Va H
    FAbsPhysicalImage B Γ f dom cod label bs es raisedBs raisedEs fullEs old lifted whole binder q r →
    D B Γ (unary Va (suc z) q) →
    D B Γ (unary Va (suc z) arg) →
    D B Γ (unary Va (suc z) (numberedTerm f cod label raisedBs fullEs)) →
    D B Γ (observed (guardedLambdaBetaObserver U L) ctx dom cod arg r (suc selected)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (inserted joined extraRaw : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (consGraph inserted (arg.relabel j) z) →
      D B Δ (appendGraph joined (old.relabel j) inserted) →
      D B Δ (parserGraph (suc joined) extraRaw) →
      D B Δ (programGraph L (suc (selected.relabel j)) ![ctx.relabel j,cod.relabel j,
        numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) (bs.relabel j) extraRaw]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsPhysicalBetaTargetsV1
