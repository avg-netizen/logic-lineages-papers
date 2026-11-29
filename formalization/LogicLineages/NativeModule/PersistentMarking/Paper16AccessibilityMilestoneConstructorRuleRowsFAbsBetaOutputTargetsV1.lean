module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (shiftArgsOne)

structure FAbsBetaInputs (V : Program 1) (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (f oldTy dom cod label oldBase oldExtras raisedBase raisedExtras lambdaExtras arg : OTerm α)
    (oldScratch liftedScratch lambdaScratch binder : OTerm α) : Prop where
  sourceZero : D B Γ (zeroShiftRaw (numberedTerm f oldTy (suc label) oldBase oldExtras))
  baseShift : D B Γ (unary shiftArgsOne raisedBase oldBase)
  extraShift : D B Γ (unary shiftArgsOne raisedExtras oldExtras)
  oldParse : D B Γ (parserGraph (suc oldScratch) oldExtras)
  liftedParse : D B Γ (parserGraph (suc liftedScratch) raisedExtras)
  lambdaParse : D B Γ (parserGraph (suc lambdaScratch) lambdaExtras)
  boundCell : D B Γ (consGraph binder (boundTerm dom z) z)
  lambdaAppend : D B Γ (appendGraph lambdaScratch liftedScratch binder)
  typedArg : D B Γ (unary V (suc z) arg)
  typedBody : D B Γ (unary V (suc z) (numberedTerm f cod label raisedBase lambdaExtras))

/-- Beta contraction of the actual FAbs lambda body computes the
numbered head at its lower label with original base and the original
extras followed by the substituted argument. Its result is the
original installed zero-depth matrix report at symbolic operands. -/
def FAbsBetaOutput : Prop :=
  ∀ (V : Program 1) (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f oldTy dom cod label oldBase oldExtras raisedBase raisedExtras lambdaExtras arg : OTerm α)
    (oldScratch liftedScratch lambdaScratch binder : OTerm α) (goal : Formula α),
    FAbsBetaInputs V B Γ f oldTy dom cod label oldBase oldExtras raisedBase raisedExtras lambdaExtras arg
      oldScratch liftedScratch lambdaScratch binder →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (inserted joined extraRaw : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (consGraph inserted (arg.relabel j) z) →
      D B Δ (appendGraph joined (oldScratch.relabel j) inserted) →
      D B Δ (parserGraph (suc joined) extraRaw) →
      D B Δ (programGraph (matrixBetaAt V H)
        (suc (numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) (oldBase.relabel j) extraRaw))
        ![arg.relabel j,numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j)
          (raisedBase.relabel j) (lambdaExtras.relabel j)]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1
