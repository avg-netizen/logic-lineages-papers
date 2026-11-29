module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionOlderTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

/-! At cutoff zero the physical cursor takes the original argument field directly. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackAfterLocal)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (stackCursor cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1 (BoundFusionRuns)

def CursorSeedAtFoundEntry : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (env ty index storedTy address tail excess raw : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast raw address)) →
    G B Γ stackCursor (rawCons (rawCons (rawCons storedTy address) tail) excess) ![env,boundTerm ty index] →
    G B Γ (cursorSeed seed) raw ![env,boundTerm ty index]

def MatrixFusionOlderZeroHit : Prop :=
  ∀ (V TV : Program 1), HeaderedSyntaxLeaf (unitAuxSyntax (zeroShiftSyntax V TV) TV) →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (old entry arg ty index gap storedTy address tail excess raw raised : OTerm α),
      let Va := unitAuxSyntax (zeroShiftSyntax V TV) TV
      let H := shiftHitLiterals Va (matrixShiftHit Va)
      let remaining := rawCons (rawCons storedTy address) tail
      Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm (suc z) gap))) →
      G B Γ stackAfterLocal (rawCons remaining excess) ![old,suc z,boundTerm ty index] →
      Nonempty (Derivation B Γ (unary rawLeast raw address)) →
      G B Γ Va (suc z) ![raw] →
      G B Γ H (suc raised) ![raw,suc z] →
      BoundFusionRuns H B Γ old entry arg z ty index raised raw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitTargetsV1
