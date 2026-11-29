module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2

/-! Open read of a complete admitted environment in its actual frame. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame typedFrameFold)

def CheckedFrameAtParse : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare scratch : OTerm α),
    G B Γ parser (suc scratch) ![bare] →
    (G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] ↔
      G B Γ (typedFrameFold scalar) (suc src) ![scratch,dst])

def CheckedFrameParserCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare : OTerm α) (goal : Formula α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ parser (suc scratch) ![bare.relabel j] →
      G B Δ (typedFrameFold scalar) (suc (src.relabel j)) ![scratch,dst.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadTargetsV1

