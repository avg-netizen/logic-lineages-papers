module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! A selected scratch erase can be moved through the actual optional
address-slot map. Both lists, the chosen context, and the rebuilt address
list are the original physical parameter and result graphs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (prependSlot addressSlots)

def addressEraseReports {α : Type} (L : Program 3) (types : List Nat)
    (raw ctx needle code rest whole reduced rebuilt : OTerm α) : Formula α :=
  scratchEraseHit raw needle code rest ⊓
    (graph2 (addressSlots L types) whole raw ctx ⊓
      (graph2 (addressSlots L types) reduced rest ctx ⊓
        graph3 (prependSlot L types) rebuilt needle reduced ctx))

def addressEraseClause {α : Type} (L : Program 3) (types : List Nat)
    (raw ctx needle code rest whole reduced rebuilt : OTerm α) : Formula α :=
  (addressEraseReports L types raw ctx needle code rest whole reduced rebuilt).imp
    (graph2 permutation (suc z) whole rebuilt)

def addressEraseMatrix {α : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) :
    Formula (α ⊕ Fin 7) :=
  let v : Fin 7 → OTerm (α ⊕ Fin 7) := fun i => .var (.inr i)
  addressEraseClause L types (raw.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

def addressEraseAt {α : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) : Formula α :=
  allBlock (addressEraseMatrix L types raw)

def addressErasePredicate {α : Type} (L : Program 3) (types : List Nat) : Formula (α ⊕ Fin 1) :=
  addressEraseAt L types (.var (.inr 0))

def addressEraseBelow {α : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) : Formula α :=
  below (addressErasePredicate L types) raw

def AddressSlotsMovesErase : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw ctx needle code rest whole reduced rebuilt : OTerm α),
    D B Γ (addressEraseReports L types raw ctx needle code rest whole reduced rebuilt) →
    D B Γ (programGraph permutation (suc z) ![whole,rebuilt])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseTargetsV1
