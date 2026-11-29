module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1

/-! The two installed lexical beta calls at one body produce a concrete
raw parallel relation. The inserted literal needs a syntax report and
no scalar address at either endpoint. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelBetaTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
  (ExchangeImagePrograms imageExchange imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenInstalledParallelBeta : Prop :=
  ∀ (F Decl TV HV : Program 1) (P : ExchangeImagePrograms),
    let Va := lexicalInstanceSyntax F Decl TV HV
    let U := matrixBetaAt Va (matrixShiftHit Va)
    let X := imageExchange P true
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (a b body x y : OTerm α),
      D B Γ (unary Va (suc z) a) →
      D B Γ (unary Va (suc z) b) →
      D B Γ (unary (imageSyntax P true) (suc z) a) →
      D B Γ (unary (imageSyntax P true) (suc z) b) →
      D B Γ (unary (imageSyntax P true) (suc z) body) →
      G B Γ X (suc z) ![a,b] → G B Γ X (suc z) ![b,a] →
      G B Γ U (suc x) ![a,body] → G B Γ U (suc y) ![b,body] →
      D B Γ (imageRelation (parallelRelation X) true x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelBetaTargetsV1
