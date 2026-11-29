module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1

/-! Actual equal canonical base coordinates and the selected FAbs argument test. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1 (fAbsArgumentsCheck)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1 (FAbsSlotStreams)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1 (PositiveSlotScalars)

def OpenFAbsCanonicalBags : Prop :=
  ∀ (i : Program 1) (Q L : Program 3) (types : List Nat),
    let G := guardedChildLeast Q L
    SelectedConstructorScratchStable i Q L types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx srcTy dstTy q r src dst f label bs es extraRaw base old joined fresh singleton : OTerm α)
      (mapped sorted packed : Fin 3 → OTerm α),
      let x := addressTerm ctx srcTy src
      let y := addressTerm ctx dstTy dst
      PositiveSlotScalars B Γ i G types ctx →
      D B Γ (eqn q (numberedTerm f srcTy (suc label) bs es)) →
      D B Γ (eqn r (numberedTerm f dstTy label bs extraRaw)) →
      D B Γ (programGraph L (suc src) ![ctx,srcTy,q]) →
      D B Γ (programGraph L (suc dst) ![ctx,dstTy,r]) →
      D B Γ (unary parsedPayload base bs) →
      D B Γ (parserGraph (suc old) es) →
      D B Γ (parserGraph (suc joined) extraRaw) →
      FAbsSlotStreams G types B Γ ctx fresh ![base,old,joined] mapped sorted packed singleton →
      D B Γ (programGraph (fAbsArgumentsCheck i G types) (suc z) ![y,x,fresh]) ∧
      D B Γ (unary (coordinateBag i G types false) (packed 0) x) ∧
      D B Γ (unary (coordinateBag i G types false) (packed 0) y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsTargetsV1
