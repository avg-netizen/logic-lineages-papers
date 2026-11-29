module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1

/-! Typed source evidence for an image already observed by the actual addressed stack. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def ImageWindowFromSelected : Prop :=
  ∀ (C W : Program 3) (Base : Program 4) (s : Settings),
    WindowEndpoints W (recursiveTypedMemo Base) →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw selected : OTerm α),
    G B Γ (memoFilteredLeast C Base s) (suc selected) ![ctx,ty,raw] →
    Nonempty (Derivation B Γ (windowAt W ctx ty selected)) →
    Nonempty (Derivation B Γ (windowAt W ctx ty raw))

def ImageAuxiliaryWindows : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV M : Program 1) (Base : Program 4),
    let C := measuredStrictCover V TV M
    let Q := joinedAuxiliaryWindow s base T V TV M
    WindowEndpoints Q (recursiveTypedMemo Base) →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx cod dom fn arg selected : OTerm α),
    G B Γ (memoFilteredLeast C Base s) (suc selected) ![ctx,cod,auxiliaryTerm dom cod fn arg] →
    Nonempty (Derivation B Γ (windowAt Q ctx cod selected)) →
    Nonempty (Derivation B Γ (windowAt Q ctx (rawCons dom cod) fn)) ∧
    Nonempty (Derivation B Γ (windowAt Q ctx dom arg))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowTargetsV1
