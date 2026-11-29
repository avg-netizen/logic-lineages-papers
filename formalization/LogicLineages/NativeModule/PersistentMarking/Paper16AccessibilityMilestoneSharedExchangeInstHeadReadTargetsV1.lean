module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

/-! Recover the actual parser and typed least reports behind observed
constructor argument membership. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (argsGuard)

abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (p : Formula α) :=
  Nonempty (Derivation B Γ p)

def GuardedArgsParserPresent : Prop :=
  ∀ (Ann TV HV Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
      (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (unary (argsGuard Ann TV HV Arrow) (suc z) raw) →
    D B Γ ((parserGraph z raw).not)

def ParsedPayloadMember : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw code key : OTerm α)
      (goal : Formula α),
    D B Γ (unary parsedPayload code raw) → D B Γ (memberGraph code key) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc (code.relabel j)) (raw.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def SelectedChildFromAddress : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type)
      (Γ : List (Formula α)) (ctx seed a aC aT aR : OTerm α) (goal : Formula α),
    D B Γ (addressReport a aC aT aR) →
    D B Γ (programGraph (childAddress L types) a ![ctx,seed]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn (aC.relabel j) (ctx.relabel j)) →
      D B Δ (programGraph L (suc (aR.relabel j)) ![ctx.relabel j,aT.relabel j,seed.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadTargetsV1
