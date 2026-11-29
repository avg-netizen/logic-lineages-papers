module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1

/-! Original slot readers and scratch observations for the two physical
constructor parents and their actual selected representatives. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)

def constructorHeaderOn {α : Type} (numbered : Bool) (raw : OTerm α) : Formula α :=
  if numbered then unary (header 5 5) (suc z) raw else unary (header 4 2) (suc z) raw

def OpenContextPhysicalSlotReads : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (numbered extra : Bool)
    (ctx ty raw head written stamp fixed moving : OTerm α),
    let active := numbered && extra
    let x := addressTerm ctx ty raw
    D B Γ (eqn raw (slotParent numbered extra head written stamp fixed moving)) →
    D B Γ (constructorHeaderOn numbered raw) ∧
    D B Γ (unary headCode head x) ∧
    D B Γ (unary (if active then extraSlots else baseSlots) moving x) ∧
    D B Γ (unary (if active then baseSlots else extraSlots) (if numbered then fixed else z) x)

def OpenContextSelectedFixedScratch : Prop :=
  ∀ (i : Program 1) (Q L : Program 3) (types : List Nat) (numbered active : Bool),
    SelectedConstructorScratchStable i Q L types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r a b otherSlots : OTerm α) (goal : Formula α),
    let S := scratchBag i (guardedChildLeast Q L) types (!active)
    let read := if active then baseSlots else extraSlots
    D B Γ (constructorHeaderOn numbered q) → D B Γ (constructorHeaderOn numbered r) →
    D B Γ (programGraph L (suc a) ![ctx,ty,q]) → D B Γ (programGraph L (suc b) ![ctx,ty,r]) →
    D B Γ (unary read otherSlots (addressTerm ctx ty q)) →
    D B Γ (unary read otherSlots (addressTerm ctx ty r)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary S scratch (addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j))) →
      D B Δ (unary S scratch (addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j))) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadTargetsV1
