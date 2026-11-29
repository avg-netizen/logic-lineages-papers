module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2

/-! Open computation of the simultaneous matrix bound callback. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackAfterLocal stackMatrixBound)

def MatrixSlotCursor : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth ty index count state : OTerm α),
  G B Γ subtract count ![depth,index] →
  (G B Γ stackAfterLocal state ![entries,depth,boundTerm ty index] ↔
    Nonempty (Derivation B Γ (repeatGraph cursorStep state count (rawCons entries z))))

def MatrixSlotLocal : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth ty index result : OTerm α),
  Nonempty (Derivation B Γ (ltF index (suc depth))) →
  (G B Γ (stackMatrixBound H) result ![entries,suc depth,boundTerm ty index] ↔
    Nonempty (Derivation B Γ (eqn result (suc (boundTerm ty index)))))

def MatrixSlotExhausted : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth ty index excess result : OTerm α),
  G B Γ ltTest z ![index,suc depth] →
  G B Γ stackAfterLocal (rawCons z excess) ![entries,suc depth,boundTerm ty index] →
  (G B Γ (stackMatrixBound H) result ![entries,suc depth,boundTerm ty index] ↔
    Nonempty (Derivation B Γ (eqn result (suc (boundTerm ty (OrdinaryArithmetic.addTerm (suc depth) excess))))))

def MatrixSlotHit : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth ty index entryType arg tail excess raw result : OTerm α),
  G B Γ ltTest z ![index,suc depth] →
  G B Γ stackAfterLocal (rawCons (rawCons (rawCons entryType arg) tail) excess)
    ![entries,suc depth,boundTerm ty index] →
  Nonempty (Derivation B Γ (unary rawLeast raw arg)) →
  (G B Γ (stackMatrixBound H) result ![entries,suc depth,boundTerm ty index] ↔
    G B Γ H result ![raw,suc depth])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenTargetsV2

