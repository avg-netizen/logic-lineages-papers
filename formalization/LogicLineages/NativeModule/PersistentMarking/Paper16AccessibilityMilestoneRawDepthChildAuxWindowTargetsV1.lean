module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof

/-! Frozen auxiliary application inversion for source row D2 of the
arithmetic accessibility proof. The parent and its two children use
the exact same joined window and the original raw application syntax. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowScalarAlgorithm (Settings)

/-- Open the physical strict and covered halves of a tag-six window.
Each raw child has both a joined-window hit and a class-search cover. -/
def JoinedAuxiliaryChildWindows : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dom cod fn arg : OTerm α),
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    Nonempty (Derivation B Γ (windowAt Q ctx ty (auxiliaryTerm dom cod fn arg))) →
    Nonempty (Derivation B Γ (eqn ty cod)) ∧
    Nonempty (Derivation B Γ (windowAt Q ctx (rawCons dom cod) fn)) ∧
    Nonempty (Derivation B Γ (windowAt Q ctx dom arg)) ∧
    Nonempty (Derivation B Γ (coverageReport C s ctx fn)) ∧
    Nonempty (Derivation B Γ (coverageReport C s ctx arg))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowTargetsV1
