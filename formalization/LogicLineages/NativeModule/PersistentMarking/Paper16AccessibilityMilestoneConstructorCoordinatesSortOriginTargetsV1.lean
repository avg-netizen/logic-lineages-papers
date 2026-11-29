module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

/-! Sort preserves the origin of every accepted arithmetic scratch
member. Insertion either keeps an input member or introduces the needle. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (insert sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open SourceComputabilityFormulaSupportProof (allOne)

def memberOrigin {α : Type} (inserted : Bool) (code param key : OTerm α) : Formula α :=
  if inserted then eqn param key ⊔ memberGraph code key else memberGraph code key

def outputOrigin {α : Type} (p : Program 2) (inserted : Bool) (code param key out : OTerm α) : Formula α :=
  (programGraph p out ![code,param] ⊓ memberGraph out key).imp (memberOrigin inserted code param key)

def allOutputOriginsBody {α : Type} (p : Program 2) (inserted : Bool) (code param key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  outputOrigin p inserted (code.relabel Sum.inl) (param.relabel Sum.inl) (key.relabel Sum.inl) (.var (.inr 0))

def allOutputOrigins {α : Type} (p : Program 2) (inserted : Bool) (code param key : OTerm α) : Formula α :=
  allOne (allOutputOriginsBody p inserted code param key)

abbrev outputOriginMotive {α : Type} (p : Program 2) (inserted : Bool) (param key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  allOutputOrigins p inserted (.var (.inr 0)) (param.relabel Sum.inl) (key.relabel Sum.inl)

def ListOriginNil (p : Program 2) (inserted : Bool) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (param key out : OTerm α),
    Nonempty (Derivation B Γ (outputOrigin p inserted z param key out))

def ListOriginCons (p : Program 2) (inserted : Bool) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code head tail param key out : OTerm α),
    Nonempty (Derivation B Γ (consGraph code head tail)) →
    Nonempty (Derivation B Γ (allOutputOrigins p inserted tail param key)) →
    Nonempty (Derivation B Γ (outputOrigin p inserted code param key out))

def ListMemberOrigin (p : Program 2) (inserted : Bool) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code param key out : OTerm α),
    Nonempty (Derivation B Γ (outputOrigin p inserted code param key out))

def sortOnTape : Program 2 := .composition sort ![.projection 0]

def SortedScratchMemberOrigin : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code key out : OTerm α),
    Nonempty (Derivation B Γ (programGraph sort out ![code])) →
    Nonempty (Derivation B Γ (memberGraph out key)) →
    Nonempty (Derivation B Γ (memberGraph code key))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1
