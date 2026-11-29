module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1

/-! Older bindings agree after the actual source frame has consumed the new entry. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionOlderTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackAfterLocal)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (stackCursor)
open Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1 (BoundFusionRuns)

def MatrixCursorAtZero : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (env ty index state : OTerm α),
    G B Γ stackAfterLocal state ![env,z,boundTerm ty index] ↔
      G B Γ stackCursor state ![env,boundTerm ty index]

def MatrixFusionOlderPositiveHit : Prop :=
  ∀ (Va : Program 1), HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (old entry arg depth ty index gap storedTy address tail excess raw raised image : OTerm α),
      let d := suc depth
      let H := shiftHitLiterals Va (matrixShiftHit Va)
      let remaining := rawCons (rawCons storedTy address) tail
      Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm (suc d) gap))) →
      G B Γ stackAfterLocal (rawCons remaining excess) ![old,suc d,boundTerm ty index] →
      Nonempty (Derivation B Γ (unary rawLeast raw address)) →
      G B Γ Va (suc z) ![raw] →
      G B Γ H (suc raised) ![raw,suc d] →
      G B Γ H (suc image) ![raw,d] →
      BoundFusionRuns H B Γ old entry arg d ty index raised image

def MatrixFusionOlderPositiveExhausted : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old entry arg depth ty index gap excess : OTerm α),
    let d := suc depth
    let before := boundTerm ty (OrdinaryArithmetic.addTerm (suc d) excess)
    let after := boundTerm ty (OrdinaryArithmetic.addTerm d excess)
    Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm (suc d) gap))) →
    G B Γ stackAfterLocal (rawCons z excess) ![old,suc d,boundTerm ty index] →
    BoundFusionRuns H B Γ old entry arg d ty index before after

def MatrixFusionOlderZeroExhausted : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old entry arg ty index gap excess : OTerm α),
    let before := boundTerm ty (OrdinaryArithmetic.addTerm (suc z) excess)
    let after := boundTerm ty excess
    Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm (suc z) gap))) →
    G B Γ stackAfterLocal (rawCons z excess) ![old,suc z,boundTerm ty index] →
    BoundFusionRuns H B Γ old entry arg z ty index before after

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionOlderTargetsV1
