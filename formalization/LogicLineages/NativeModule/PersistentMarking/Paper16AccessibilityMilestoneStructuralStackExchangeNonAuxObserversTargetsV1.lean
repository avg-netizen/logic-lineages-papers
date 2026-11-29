module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralChildGuardEdgeProof

/-! Actual common observer reports on nonauxiliary raw structural exchange. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def CommonChildGuardReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx ty a b : OTerm α) : Prop :=
  ∀ O ∈ childGuardObservers, ∃ v, D B Γ (observe O ctx ty a v) ∧ D B Γ (observe O ctx ty b v)

def OpenPackedNonAuxObserverReports : Prop :=
  ∀ (tag : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty : OTerm α) (fs gs : List (OTerm α)),
    tag ∈ [2,4,5] →
    CommonChildGuardReports B Γ ctx ty (packedEndpoint tag fs) (packedEndpoint tag gs)

def OpenStructuralNonAuxObserverCases : Prop :=
  ∀ (P : ExchangeImagePrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b : OTerm α) (goal : Formula α),
    D B Γ (unary (imageSyntax P true) (suc z) a) →
    D B Γ (unary (imageSyntax P true) (suc z) b) →
    D B Γ (unary termShape z a) →
    G B Γ (imageExchange P true) (suc z) ![a,b] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      CommonChildGuardReports B Δ (ctx.relabel j) (ty.relabel j) (a.relabel j) (b.relabel j) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1
