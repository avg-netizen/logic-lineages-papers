module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelBetaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationProofV1

/-! Frozen target SHA-256 `a98466586ad608135f75f790dac155bc1d55bce26521f64adf70106a0dbee005`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelBetaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
  (imageRelation MatrixRelationCongruence BoundMatrixRelationAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundProofV1 (exact_OpenLexicalHeterogeneousBound)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixProofV1 (exact_OpenHeterogeneousMatrixRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelBetaTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationProofV1 (exact_OpenParallelMatrixRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms imageExchange imageSyntax)

attribute [local irreducible] programGraph lexicalInstanceSyntax matrixBetaAt
  matrixShiftHit shiftHitLiterals boundInstance

private theorem positiveColumn (V : Program 1) (H : Program 2)
    (ok : HeaderedSyntaxLeaf V) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (a body x : OTerm α)
    (run : G B Γ (matrixBetaAt V H) (suc x) ![a,body]) :
    D B Γ (matrixColumnReport true (boundInstance (shiftHitLiterals V H)) a z body x) :=
  exact_OpenInstalledMatrixPositive V H ok B α Γ a body x run

private theorem applyColumns (P : ExchangeImagePrograms) (F : Program 3)
    (R : Bool → Program 2) (laws : MatrixRelationCongruence R)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b body x y : OTerm α) (bound : BoundMatrixRelationAt F R B Γ a b)
    (syntaxBody : D B Γ (unary (imageSyntax P true) (suc z) body))
    (left : D B Γ (matrixColumnReport true F a z body x))
    (right : D B Γ (matrixColumnReport true F b z body y)) :
    D B Γ (imageRelation R true x y) :=
  exact_OpenHeterogeneousMatrixRelation {P with bound := F} R laws true B α Γ a b body z x y
    bound syntaxBody left right

theorem exact_OpenInstalledParallelBeta : OpenInstalledParallelBeta := by
  intro F Decl TV HV P Va U X B α Γ a b body x y va vb syntaxA syntaxB syntaxBody direct back left right
  let S := shiftHitLiterals Va (matrixShiftHit Va)
  let R := parallelRelation X
  have headers : HeaderedSyntaxLeaf Va := exact_LexicalInstanceHeaders F Decl TV HV
  have first : D B Γ (matrixColumnReport true (boundInstance S) a z body x) :=
    positiveColumn Va (matrixShiftHit Va) headers B α Γ a body x left
  have second : D B Γ (matrixColumnReport true (boundInstance S) b z body y) :=
    positiveColumn Va (matrixShiftHit Va) headers B α Γ b body y right
  have laws := exact_OpenParallelMatrixRelation X
  have bound : BoundMatrixRelationAt (boundInstance S) R B Γ a b := by
    change BoundMatrixRelationAt (boundInstance (lexicalInstanceShift F Decl TV HV)) R B Γ a b
    exact exact_OpenLexicalHeterogeneousBound F Decl TV HV P R laws.1 laws.2
      B α Γ a b va vb syntaxA syntaxB direct back
  exact applyColumns P (boundInstance S) R laws.1 B α Γ a b body x y bound syntaxBody first second

#print axioms exact_OpenInstalledParallelBeta

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelBetaProofV1
