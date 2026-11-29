module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1

/-! Pure capture-avoiding shift preserves one original raw structural
exchange at a common amount/cutoff. No scalar address for an inserted
literal argument is assumed. This is not heterogeneous substitution. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms imageExchange imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)

def OpenShiftMatrixRawExchange : Prop :=
  ∀ (P : ExchangeImagePrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (amount cutoff a b left right : OTerm α),
    D B Γ (unary (imageSyntax P true) (suc z) a) →
    D B Γ (unary (imageSyntax P true) (suc z) b) →
    G B Γ (imageExchange P true) (suc z) ![a,b] →
    G B Γ matrixShiftValue (suc left) ![amount,cutoff,a] →
    G B Γ matrixShiftValue (suc right) ![amount,cutoff,b] →
    D B Γ (rawExchangeImage (imageExchange P true) left right)

def OpenInstalledShiftRawExchange : Prop :=
  ∀ (P : ExchangeImagePrograms) (V : Program 1), HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (amount a b left right : OTerm α),
      D B Γ (unary (imageSyntax P true) (suc z) a) →
      D B Γ (unary (imageSyntax P true) (suc z) b) →
      D B Γ (unary V (suc z) a) → D B Γ (unary V (suc z) b) →
      G B Γ (imageExchange P true) (suc z) ![a,b] →
      G B Γ (shiftHitLiterals V (matrixShiftHit V)) (suc left) ![a,amount] →
      G B Γ (shiftHitLiterals V (matrixShiftHit V)) (suc right) ![b,amount] →
      D B Γ (rawExchangeImage (imageExchange P true) left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeTargetsV1
