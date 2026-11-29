module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

def OpenLexicalShiftCases : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg amount : OTerm α) (goal : Formula α),
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (lexicalInstanceShift F Decl TV HV) (suc image) ![arg.relabel j,amount.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenLexicalShiftNeutralAtZero : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg amount image : OTerm α),
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc image) ![arg,amount]) →
    D B Γ ((eqn amount z).imp (eqn arg image))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesTargetsV1
