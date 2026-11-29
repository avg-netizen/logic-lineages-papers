module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenTargetsV2

/-! Moving one binder into the stack advances the pushed cursor by one. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackAfterLocal)

def CursorRepeatAcrossPush : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entry old count out : OTerm α),
    Nonempty (Derivation B Γ (repeatGraph cursorStep out count (rawCons old z))) ↔
      Nonempty (Derivation B Γ (repeatGraph cursorStep out (suc count) (rawCons (rawCons entry old) z)))

def MatrixPushCursorAgreement : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entry old depth ty index gap state : OTerm α),
    Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm (suc depth) gap))) →
    (G B Γ stackAfterLocal state ![old,suc depth,boundTerm ty index] ↔
      G B Γ stackAfterLocal state ![rawCons entry old,depth,boundTerm ty index])

def MatrixPushCursorNewest : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth ty state : OTerm α),
    G B Γ stackAfterLocal state ![entries,depth,boundTerm ty depth] ↔
      Nonempty (Derivation B Γ (eqn state (rawCons entries z)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorTargetsV1
