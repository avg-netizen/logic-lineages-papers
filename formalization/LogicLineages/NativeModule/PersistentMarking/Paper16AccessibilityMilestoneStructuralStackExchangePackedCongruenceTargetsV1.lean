module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
public import Mathlib.Data.List.Forall2

/-! Original arithmetic equality respects every field of a physical packed constructor. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def PackedEndpointCongruence : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (tag : Nat) (fs gs : List (OTerm α)),
    List.Forall₂ (fun x y => D B Γ (eqn x y)) fs gs →
    D B Γ (eqn (packedEndpoint tag fs) (packedEndpoint tag gs))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceTargetsV1
