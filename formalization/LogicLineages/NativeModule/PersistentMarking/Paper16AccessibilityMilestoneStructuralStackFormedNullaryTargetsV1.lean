module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeadWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowTargets

/-! Actual recontextualization of both nullary constructor encodings. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverHeadWindowTargets (headArity headKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1 (formedResultBase)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1 (nullaryHead nullaryHeadBase)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def nullaryResultBase (s : Settings) (seed : Program 2) (T : Program 1) : Program 2 :=
  formedResultBase s (nullaryHeadBase (bottomFrontWindow T seed)) T

def FormedNullaryHeadReplay : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV M : Program 1) (numbered : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst ty parsed head : OTerm α) (tail : List (OTerm α)),
    let base := nullaryResultBase s seed T
    let Q := joinedAuxiliaryWindow s base T V TV M
    let raw := headKey numbered head tail
    (head :: tail).length = headArity numbered →
    G B Γ nullaryHead (suc z) ![raw] →
    Nonempty (Derivation B Γ (windowAt Q src ty raw)) →
    G B Γ parser (suc parsed) ![dst] →
    Nonempty (Derivation B Γ (windowAt Q dst ty raw))

def FormedNullaryConstructorReplay : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst ty parsed head special number : OTerm α),
    let Q := joinedAuxiliaryWindow s (nullaryResultBase s seed T) T V TV M
    G B Γ parser (suc parsed) ![dst] →
    (Nonempty (Derivation B Γ (windowAt Q src ty (ordinaryKey head z))) →
      Nonempty (Derivation B Γ (windowAt Q dst ty (ordinaryKey head z)))) ∧
    (Nonempty (Derivation B Γ (windowAt Q src ty (numberedTerm head special number z z))) →
      Nonempty (Derivation B Γ (windowAt Q dst ty (numberedTerm head special number z z))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1
