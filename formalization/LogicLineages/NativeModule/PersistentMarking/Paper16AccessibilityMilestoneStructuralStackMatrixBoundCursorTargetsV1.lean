module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2

/-! Use the same sparse cursor when the number of retained binders is literally zero. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep stackCursor)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)

def RawStackCursor : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (entries ty idx state : OTerm α),
    G B Γ stackCursor state ![entries,boundTerm ty idx] ↔
      Nonempty (Derivation B Γ (repeatGraph cursorStep state idx (rawCons entries z)))

def MatrixBoundZeroExhausted : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries ty idx excess : OTerm α),
    Nonempty (Derivation B Γ (repeatGraph cursorStep (rawCons z excess) idx (rawCons entries z))) →
    G B Γ (stackMatrixBound H) (suc (boundTerm ty excess)) ![entries,z,boundTerm ty idx]

def MatrixBoundZeroHit : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries ty idx store addr rest raw : OTerm α),
    Nonempty (Derivation B Γ
      (repeatGraph cursorStep (rawCons (rawCons (rawCons store addr) rest) z) idx (rawCons entries z))) →
    G B Γ rawLeast raw ![addr] →
    G B Γ (stackMatrixBound H) (suc raw) ![entries,z,boundTerm ty idx]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorTargetsV1
