module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomMatrixProofV1

/-! Frozen target SHA-256 `4f2c1db803a8213a75cbe64e71649e21ff90bcca51a1fb9a2841e12f84f5653c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneSharedExchangeFreeBottomMatrixProofV1 (exact_OpenFreeMatrixBottomReflection)
open Paper16AccessibilityMilestoneSharedExchangeFreeBottomTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph lexicalInstanceSyntax matrixBetaAt
  matrixShiftHit shiftHitLiterals boundInstance

private theorem positiveColumn (V : Program 1) (H : Program 2)
    (headered : HeaderedSyntaxLeaf V) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (a body image : OTerm α)
    (run : G B Γ (matrixBetaAt V H) (suc image) ![a,body]) :
    D B Γ (matrixColumnReport true (boundInstance (shiftHitLiterals V H)) a z body image) :=
  exact_OpenInstalledMatrixPositive V H headered B α Γ a body image run

theorem exact_OpenFreeInstanceBottomReflection : OpenFreeInstanceBottomReflection := by
  intro F Decl TV HV B α Γ dom name raw image ty arg inserted valid actual same
  let Va := lexicalInstanceSyntax F Decl TV HV
  change G B Γ (matrixBetaAt Va (matrixShiftHit Va)) (suc image) ![arg,raw] at actual
  have headers : HeaderedSyntaxLeaf Va := exact_LexicalInstanceHeaders F Decl TV HV
  have matrix : D B Γ (matrixColumnReport true (boundInstance (lexicalInstanceShift F Decl TV HV))
      arg z raw image) :=
    positiveColumn Va (matrixShiftHit Va) headers B α Γ arg raw image actual
  exact exact_OpenFreeMatrixBottomReflection F Decl TV HV B α Γ dom name z raw image ty inserted valid matrix same

#print axioms exact_OpenFreeInstanceBottomReflection

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomProofV1
