module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1

/-! Bound observer and raw projection for the very same structural exchange used by
the original joined least-class transport. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def OpenStructuralExchangeEndpointCases : Prop :=
  ∀ (P : ExchangeImagePrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b : OTerm α) (goal : Formula α),
    G B Γ (structuralExchangeProgram P) (suc z) ![a,b] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (tag arity : Nat) (fs gs : List (OTerm β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      (tag,arity) ∈ [(2,2),(4,2),(5,5),(6,4)] →
      fs.length = arity → gs.length = arity →
      D B Δ (eqn (a.relabel j) (packedEndpoint tag fs)) →
      D B Δ (eqn (b.relabel j) (packedEndpoint tag gs)) →
      G B Δ (imageExchange P true) (suc z) ![packedEndpoint tag fs,packedEndpoint tag gs] →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenStructuralMemoNonAuxExchange : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q r : OTerm α),
    let X := structuralExchangeProgram P
    let Base := joinedBiAuxBase s X base T V TV baseM
    D B Γ (unary termShape z q) →
    D B Γ (acceptEdge (recursiveTypedMemo Base) ctx ty q r) →
    G B Γ X (suc z) ![q,r]

def StructuralMemoPreservesBound : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1),
    let X := structuralExchangeProgram P
    let Base := joinedBiAuxBase s X base T V TV baseM
    Preserves (recursiveTypedMemo Base) boundObserver

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundTargetsV1
