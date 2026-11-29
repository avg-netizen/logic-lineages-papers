module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! Exact physical recursion and zero omission of the original
constructor address-slot map. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (childAddress prependSlot addressSlots)

def OpenPrependSlotShape : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (seed tail ctx out : OTerm α) (goal : Formula α),
    D B Γ (programGraph (prependSlot L types) out ![seed,tail,ctx]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph (childAddress L types) z ![ctx.relabel j,seed.relabel j]) →
      D B Δ (eqn (out.relabel j) (tail.relabel j)) → D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph (childAddress L types) (suc n) ![ctx.relabel j,seed.relabel j]) →
      D B Δ (consGraph (out.relabel j) (suc n) (tail.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenAddressSlotsCons : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw seed tail ctx out : OTerm α) (goal : Formula α),
    D B Γ (consGraph raw seed tail) →
    D B Γ (programGraph (addressSlots L types) out ![raw,ctx]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mapped : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph (addressSlots L types) mapped ![tail.relabel j,ctx.relabel j]) →
      D B Δ (programGraph (prependSlot L types) (out.relabel j) ![seed.relabel j,mapped,ctx.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def AddressSlotsNilRead : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx out : OTerm α),
    D B Γ (programGraph (addressSlots L types) out ![z,ctx]) → D B Γ (eqn out z)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
