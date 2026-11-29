module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1 (fAbsExtraCover)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1 (fAbsArgumentsCheck)

def ExtraImageOrigin (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (extra old fresh : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (child : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (memberGraph (extra.relabel j) child) →
    D B Δ (memberGraph (old.relabel j) child ⊔ eqn (fresh.relabel j) child)

def FAbsExtraIntro : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (extra old fresh : OTerm α),
    ExtraImageOrigin B Γ extra old fresh →
    D B Γ (programGraph fAbsExtraCover (suc z) ![extra,old,fresh])

def FAbsArgumentsIntro : Prop :=
  ∀ (i : Program 1) (slot : Program 3) (types : List Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (y x fresh base extra old : OTerm α),
    D B Γ (unary (scratchBag i slot types false) base x) →
    D B Γ (unary (scratchBag i slot types false) base y) →
    D B Γ (unary (scratchBag i slot types true) old x) →
    D B Γ (unary (scratchBag i slot types true) extra y) →
    ExtraImageOrigin B Γ extra old fresh →
    D B Γ (programGraph (fAbsArgumentsCheck i slot types) (suc z) ![y,x,fresh])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroTargetsV1
