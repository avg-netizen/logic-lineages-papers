module
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

/-! Bounds on the actual sparse polynomial certificate codes. These
finite field-list bounds do not supply dynamic witness/fuel estimates. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)

def OpenSparsePairWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a A b C : OTerm α),
    D B Γ (ltF a (suc A)) → D B Γ (ltF b (suc C)) →
    D B Γ (ltF (pairTerm a b) (suc (pairTerm A C)))

def OpenSparseConsWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a A b C : OTerm α),
    D B Γ (ltF a (suc A)) → D B Γ (ltF b (suc C)) →
    D B Γ (ltF (rawCons a b) (suc (rawCons A C)))

def OpenPackedBodyWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs ys : List (OTerm α)),
    List.Forall₂ (fun a b => D B Γ (ltF a (suc b))) xs ys →
    D B Γ (ltF (packedBody xs) (suc (packedBody ys)))

def OpenPackedNodeWeak : Prop :=
  ∀ (tag : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs ys : List (OTerm α)),
    List.Forall₂ (fun a b => D B Γ (ltF a (suc b))) xs ys →
    D B Γ (ltF (rawCons (numeral tag) (packedBody xs))
      (suc (rawCons (numeral tag) (packedBody ys))))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsTargetsV1
