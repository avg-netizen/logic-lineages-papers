module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1

/-! The Stat canonical coordinate keeps the exact mapped, sorted and
repacked physical scratch output. The same report transfers across
canonical selection in the installed memo. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (addressSlots baseSlots extraSlots scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1 (PositiveSlotScalars)

def OpenStatCanonicalCoordinate : Prop :=
  ∀ (i : Program 1) (Q L : Program 3) (types : List Nat) (extras : Bool),
    let G := guardedChildLeast Q L
    let reader := if extras then extraSlots else baseSlots
    SelectedConstructorScratchStable i Q L types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty seed selected slot raw mapped sorted coord : OTerm α),
      PositiveSlotScalars B Γ i G types ctx →
      (D B Γ (unary (header 4 2) (suc z) seed) ∨ D B Γ (unary (header 5 5) (suc z) seed)) →
      D B Γ (programGraph L (suc selected) ![ctx,ty,seed]) →
      D B Γ (unary reader slot (addressTerm ctx ty seed)) →
      D B Γ (unary parsedPayload raw slot) →
      D B Γ (programGraph (addressSlots G types) mapped ![raw,ctx]) →
      D B Γ (unary sort sorted mapped) →
      D B Γ (unary repack coord sorted) →
      D B Γ (unary (scratchBag i G types extras) sorted (addressTerm ctx ty selected)) ∧
      D B Γ (unary (coordinateBag i G types extras) coord (addressTerm ctx ty selected))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesTargetsV1
