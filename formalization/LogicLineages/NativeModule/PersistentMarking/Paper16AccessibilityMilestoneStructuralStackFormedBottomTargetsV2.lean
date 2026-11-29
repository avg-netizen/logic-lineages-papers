module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoverageReplayTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipTargets

/-! Retain a typed bottom across an actual change of lexical context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedBottomTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1 (formedResultBase)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def FormedBottomRecontextualizes : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (src dst ty parsed : OTerm α),
    let base := formedResultBase s (bottomFrontWindow T seed) T
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let raw := typeLeafTerm ty
    Nonempty (Derivation B Γ (windowAt Q src ty raw)) →
    G B Γ parser (suc parsed) ![dst] →
    G B Γ T (suc z) ![ty] →
    Nonempty (Derivation B Γ (literalMembership s.types ty)) →
    Nonempty (Derivation B Γ (windowAt Q dst ty raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedBottomTargetsV2
