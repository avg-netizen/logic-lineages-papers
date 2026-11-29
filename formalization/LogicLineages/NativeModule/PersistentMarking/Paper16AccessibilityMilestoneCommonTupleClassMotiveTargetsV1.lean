module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPackedLeastOnProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOpenRoundsTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedSeenDefinitions

/-! Formula motives travel through the actual finite class rounds.
This permits arbitrary fixed typed constructor/list context parameters
without encoding them in a new arithmetic observer program. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseOpenRoundsTargets (roundGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)

abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (φ : Formula α) :=
  Nonempty (Derivation B Γ φ)

def motiveAt {α : Type} (θ : Formula (α ⊕ Fin 1)) (x : OTerm α) : Formula α :=
  instantiate θ (emb x)

def motiveRename {α β : Type} (θ : Formula (α ⊕ Fin 1)) (j : α → β) : Formula (β ⊕ Fin 1) :=
  θ.relabel (Sum.map j id)

def ClassMotiveStep (E : Program 4) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (ctx ty : OTerm α) (θ : Formula (α ⊕ Fin 1)) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (x y : OTerm β),
    (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
    D B Δ (acceptEdge E (ctx.relabel j) (ty.relabel j) x y) →
    D B Δ (motiveAt (motiveRename θ j) x) → D B Δ (motiveAt (motiveRename θ j) y)

def OpenRoundMotiveTransport : Prop :=
  ∀ (E : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fuel vertices ctx ty seed out chosen : OTerm α) (θ : Formula (α ⊕ Fin 1)),
    ClassMotiveStep E B Γ ctx ty θ →
    D B Γ (motiveAt θ seed) →
    D B Γ (roundGraph E out fuel vertices ctx ty seed) →
    D B Γ (memberGraph out chosen) → D B Γ (motiveAt θ chosen)

def OpenClassMotiveTransport : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty seed selected : OTerm α)
    (θ : Formula (α ⊕ Fin 1)),
    ClassMotiveStep E B Γ ctx ty θ → D B Γ (motiveAt θ seed) →
    D B Γ (leastOnGraph C E s ctx ty seed selected) → D B Γ (motiveAt θ selected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
