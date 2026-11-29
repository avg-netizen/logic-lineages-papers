module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundCarrierTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredScratchProof

/-! Introduce the physical selected bound window using its own lexical slot. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

def BoundWindowInContext : Prop :=
  ∀ (s : Settings) (inner : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty i parsed : OTerm α),
    let raw := namedTerm 1 ty i
    let baseM := namedMeasureBase M
    let base := finiteResultBase s (variableFrontWindow T (boundFrontWindow T inner))
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    Nonempty (Derivation B Γ (literalMembership s.types ty)) →
    Nonempty (Derivation B Γ (unary T (suc z) ty)) →
    Nonempty (Derivation B Γ (unary parser (suc parsed) ctx)) →
    Nonempty (Derivation B Γ (programGraph slotCheck (suc z) ![i,ctx,ty])) →
    Nonempty (Derivation B Γ (unary V (suc z) raw)) →
    Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) ∧
    Nonempty (Derivation B Γ (coverageReport C s ctx raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWindowTargetsV1
