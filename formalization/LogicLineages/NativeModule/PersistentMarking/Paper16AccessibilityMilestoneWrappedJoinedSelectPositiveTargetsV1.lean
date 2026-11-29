module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions

/-! All members emitted by the original address-slot mapper are positive.
Zero skips a slot; it never becomes an emitted member. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open SourceComputabilityFormulaSupportProof (allOne)

def zeroExcludedAt {α : Type} (L : Program 3) (types : List Nat) (code ctx out : OTerm α) : Formula α :=
  (programGraph (addressSlots L types) out ![code,ctx]).imp ((memberGraph out z).not)

def allZeroExcludedBody {α : Type} (L : Program 3) (types : List Nat) (code ctx : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  zeroExcludedAt L types (code.relabel Sum.inl) (ctx.relabel Sum.inl) (.var (.inr 0))

def allZeroExcluded {α : Type} (L : Program 3) (types : List Nat) (code ctx : OTerm α) : Formula α :=
  allOne (allZeroExcludedBody L types code ctx)

def zeroExcludedMotive {α : Type} (L : Program 3) (types : List Nat) (ctx : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  allZeroExcluded L types (.var (.inr 0)) (ctx.relabel Sum.inl)

def OpenAddressSlotsExcludesZero : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (code ctx out : OTerm α),
    D B Γ (programGraph (addressSlots L types) out ![code,ctx]) →
    D B Γ ((memberGraph out z).not)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveTargetsV1
