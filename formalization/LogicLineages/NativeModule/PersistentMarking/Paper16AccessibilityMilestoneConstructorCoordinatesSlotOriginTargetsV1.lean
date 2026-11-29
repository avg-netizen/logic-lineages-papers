module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

/-! Recover an original raw argument occurrence from membership in the
actual list-mapped constructor address scratch. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (allOne existsOne)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

def originFields (L : Program 3) (types : List Nat) {α : Type} (code ctx key seed : OTerm α) : Formula α :=
  memberGraph code seed ⊓ programGraph (childAddress L types) key ![ctx,seed]

def originBody (L : Program 3) (types : List Nat) {α : Type} (code ctx key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  originFields L types (code.relabel Sum.inl) (ctx.relabel Sum.inl) (key.relabel Sum.inl) (.var (.inr 0))

def origin (L : Program 3) (types : List Nat) {α : Type} (code ctx key : OTerm α) : Formula α :=
  existsOne (originBody L types code ctx key)

def atOutput (L : Program 3) (types : List Nat) {α : Type} (code ctx key output : OTerm α) : Formula α :=
  (programGraph (addressSlots L types) output ![code,ctx] ⊓ memberGraph output key).imp
    (origin L types code ctx key)

def allOutputsBody (L : Program 3) (types : List Nat) {α : Type} (code ctx key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  atOutput L types (code.relabel Sum.inl) (ctx.relabel Sum.inl) (key.relabel Sum.inl) (.var (.inr 0))

def allOutputs (L : Program 3) (types : List Nat) {α : Type} (code ctx key : OTerm α) : Formula α :=
  allOne (allOutputsBody L types code ctx key)

abbrev originMotive (L : Program 3) (types : List Nat) {α : Type} (ctx key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  allOutputs L types (.var (.inr 0)) (ctx.relabel Sum.inl) (key.relabel Sum.inl)

def ConstructorSlotOrigin : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (code ctx key output : OTerm α), Nonempty (Derivation B Γ (atOutput L types code ctx key output))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1
