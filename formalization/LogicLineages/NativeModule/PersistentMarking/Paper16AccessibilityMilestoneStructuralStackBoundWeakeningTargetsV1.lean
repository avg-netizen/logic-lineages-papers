module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof

/-! A literal bound term under the same physical stack shift and typed window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWeakeningTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

abbrev boundReplayBase (s : Settings) (T : Program 1) (inner : Program 2) : Program 2 :=
  finiteResultBase s (variableFrontWindow T (boundFrontWindow T inner))

def BoundWindowSlotAtParser : Prop :=
  ∀ (s : Settings) (inner : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty index parsed : OTerm α),
    let Q := joinedAuxiliaryWindow s (boundReplayBase s T inner) T V TV M
    G B Γ parser (suc parsed) ![ctx] →
    Nonempty (Derivation B Γ (windowAt Q ctx ty (namedTerm 1 ty index))) →
    Nonempty (Derivation B Γ (literalMembership s.types ty)) ∧
    G B Γ T (suc z) ![ty] ∧ G B Γ slotCheck (suc z) ![index,ctx,ty]

def BoundWindowWeakening : Prop :=
  ∀ (s : Settings) (inner : Program 2) (T TV V₀ M : Program 1) (H : Program 2)
    (W : List ProbeTy), s.types = finiteCodes W → OpenRankTypeGuards W T TV →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx binder ty index : OTerm α),
    let V := variableFrontSyntax TV (selectedValidity (boundSyntax TV V₀))
    let Va := unitAuxSyntax V TV
    let Q := joinedAuxiliaryWindow s (boundReplayBase s T inner) T V TV (namedMeasureBase M)
    let next := rawCons binder ctx
    let raw := namedTerm 1 ty index
    let shifted := namedTerm 1 ty (OrdinaryArithmetic.addTerm index (suc z))
    G B Γ TV (suc z) ![binder] →
    G B Γ (typedContextGuard TV) (suc z) ![ctx] →
    Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) →
    G B Γ (typedContextGuard TV) (suc z) ![next] ∧
    Nonempty (Derivation B Γ (windowAt Q next ty shifted)) ∧
    G B Γ (shiftHitLiterals Va H) (suc shifted) ![raw,suc z]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWeakeningTargetsV1
