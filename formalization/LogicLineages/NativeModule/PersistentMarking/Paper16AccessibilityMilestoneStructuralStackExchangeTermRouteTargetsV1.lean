module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets

/-! Exact open routing and field reads of the original term exchange program. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (rawSource rawTarget)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open SourceComputabilityFormulaSupportProof (numeral)

def exchangeRouteAt (left right : Nat) : List (Nat × Program 4) → Program 4
  | [] => constantZero 4
  | (tag,r) :: rest => if left = tag ∧ right = tag then r else exchangeRouteAt left right rest

def OpenExchangeTermRoute : Prop :=
  ∀ (left right : Nat) (route : List (Nat × Program 4)) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (xs : Fin 4 → OTerm α) (fb gb fp gp output : OTerm α),
    G B Γ rawSource (rawCons (numeral left) fb) xs →
    G B Γ rawTarget (rawCons (numeral right) gb) xs →
    D B Γ (parserGraph (suc fp) fb) →
    D B Γ (parserGraph (suc gp) gb) →
    (G B Γ (exchangeTermRoute route) output xs ↔
      G B Γ (exchangeRouteAt left right route) output xs)

def OpenPackedExchangeField : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : OTerm α) (fields : List (OTerm α)) (index : Nat),
    index < fields.length →
    D B Γ (unary (field index) (fields.getD index z) (rawCons tag (packedBody fields)))

def OpenExchangeFieldEquality : Prop :=
  ∀ (i : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 4 → OTerm α) (left right : OTerm α),
    G B Γ (sourceField i) left xs →
    G B Γ (targetField i) right xs →
    (G B Γ (equalField i) (suc z) xs ↔ D B Γ (eqn left right))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1
