module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1

/-! The exhausted cursor preserves the still-free lexical index. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep cursorSeed)

def EmptyCursorRepeat : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (idx : OTerm α),
    Nonempty (Derivation B Γ (repeatGraph cursorStep (rawCons z idx) idx (rawCons z z)))

def CursorSeedEmpty : Prop :=
  ∀ (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty idx out : OTerm α),
    G B Γ (cursorSeed seed) out ![z,boundTerm ty idx] ↔
      Nonempty (Derivation B Γ (eqn out (boundTerm ty idx)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyTargetsV1
