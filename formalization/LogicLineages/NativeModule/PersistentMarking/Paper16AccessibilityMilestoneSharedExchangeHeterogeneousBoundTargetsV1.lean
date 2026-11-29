module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

/-! The actual lexical singleton bound rule at two inserted raw terms.
A hit may shift both terms. The retained and decremented branches are
identical even when the inserted terms differ. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
  (imageRelation MatrixRelationCongruence BoundMatrixRelationAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
  (ExchangeImagePrograms imageExchange imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def ContainsRawBothWays (R : Bool → Program 2) (X : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D B Γ (rawExchangeImage X x y) → D B Γ (rawExchangeImage X y x) →
    D B Γ (imageRelation R true x y)

def OpenLexicalHeterogeneousBound : Prop :=
  ∀ (F Decl TV HV : Program 1) (P : ExchangeImagePrograms) (R : Bool → Program 2),
    MatrixRelationCongruence R → ContainsRawBothWays R (imageExchange P true) →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    let Va := lexicalInstanceSyntax F Decl TV HV
    let H := lexicalInstanceShift F Decl TV HV
    D B Γ (unary Va (suc z) a) → D B Γ (unary Va (suc z) b) →
    D B Γ (unary (imageSyntax P true) (suc z) a) →
    D B Γ (unary (imageSyntax P true) (suc z) b) →
    G B Γ (imageExchange P true) (suc z) ![a,b] →
    G B Γ (imageExchange P true) (suc z) ![b,a] →
    BoundMatrixRelationAt (boundInstance H) R B Γ a b

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1
