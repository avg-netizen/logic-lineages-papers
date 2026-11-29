module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV2

/-! The two original sparse cons exchange alternatives, read and introduced on the same pair table. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1

def exchangeListAlternatives {α : Type} (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (a b t u : OTerm α) : Formula α :=
  (programGraph (exchangeProjection true H Dec Bag) (suc z) ![a,b] ⊓ eqn t u) ⊔
    (eqn a b ⊓ programGraph (exchangeProjection false H Dec Bag) (suc z) ![t,u])

def OpenExchangeConsParts : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b t u : OTerm α),
    (G B Γ (exchangeProjection false H Dec Bag) (suc z) ![rawCons a t,rawCons b u] ↔
      D B Γ (exchangeListAlternatives H Dec Bag a b t u))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1
