module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1

/-! Rebuild the unchanged free leaf in the actual destination context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedFreeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralMeasuredAuxiliaryCoverProof (namedMeasureBase)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1 (formedResultBase)

def FormedFreeDestination : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T TV V₀ M₀ : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (dst ty index : OTerm α),
    let V := variableFrontSyntax TV (selectedValidity (boundSyntax TV V₀))
    let Q := joinedAuxiliaryWindow s (formedResultBase s seed T) T V TV (namedMeasureBase M₀)
    G B Γ (typedContextGuard TV) (suc z) ![dst] →
    G B Γ T (suc z) ![ty] →
    G B Γ TV (suc z) ![ty] →
    Nonempty (Derivation B Γ (literalMembership s.types ty)) →
    Nonempty (Derivation B Γ (windowAt Q dst ty (namedTerm 0 ty index)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedFreeTargetsV1
