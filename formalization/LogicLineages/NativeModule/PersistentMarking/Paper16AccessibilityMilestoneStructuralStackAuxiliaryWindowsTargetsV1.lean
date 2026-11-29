module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1

/-! Exact child typing on the actual joined typed frame window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def CoveredMemoWindowReports : Prop :=
  ∀ (C : Program 3) (s : Settings) (base : Program 2) (T V : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α),
    Nonempty (Derivation B Γ (windowAt (coveredMemoWindow C s base T V) ctx ty raw)) →
    Nonempty (Derivation B Γ (coverageReport C s ctx raw)) ∧ G B Γ V (suc z) ![raw]

def JoinedAuxiliaryChildren : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx dom cod fn arg : OTerm α),
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let Va := unitAuxSyntax V TV
    Nonempty (Derivation B Γ (windowAt Q ctx cod (auxiliaryTerm dom cod fn arg))) →
    Nonempty (Derivation B Γ (windowAt Q ctx (rawCons dom cod) fn)) ∧
    Nonempty (Derivation B Γ (windowAt Q ctx dom arg)) ∧
    G B Γ Va (suc z) ![fn] ∧ G B Γ Va (suc z) ![arg]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1
