module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneNamedLeafMemoTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof

/-! Physical bound syntax and its occurrence in the production cover. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (TermSyntaxCalibrated)
open NumberedWindowInternalCoverLambdaSyntaxRowTargets (TypeSyntaxCalibrated)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableCheck variableFrontSyntax)

def boundSyntax (TV V : Program 1) : Program 1 :=
  branch boundShape V (variableCheck TV)

def BoundSyntaxCalibrated : Prop :=
  ∀ TV V : Program 1, TypeSyntaxCalibrated TV → TermSyntaxCalibrated V →
    TermSyntaxCalibrated (boundSyntax TV V)

def InstalledBoundSyntax : Prop :=
  ∀ (TV V : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty i : OTerm α),
    Nonempty (Derivation B Γ (unary TV (suc z) ty)) →
    Nonempty (Derivation B Γ
      (unary (variableFrontSyntax TV (selectedValidity (boundSyntax TV V))) (suc z) (namedTerm 1 ty i)))

def BoundUnitSyntax : Prop :=
  ∀ (V TV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty i : OTerm α),
    Nonempty (Derivation B Γ (unary V (suc z) (namedTerm 1 ty i))) →
    Nonempty (Derivation B Γ (unary (unitAuxSyntax V TV) (suc z) (namedTerm 1 ty i)))

def BoundChosenMeasure : Prop :=
  ∀ (M : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty i value : OTerm α),
    Nonempty (Derivation B Γ (unary (chosenMeasure (namedMeasureBase M)) value (namedTerm 1 ty i))) →
    Nonempty (Derivation B Γ (codePair value (suc z) i))

def BoundOwnCover : Prop :=
  ∀ (V TV M : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty i vertices : OTerm α),
    Nonempty (Derivation B Γ (memberGraph (typesTerm s α) ty)) →
    Nonempty (Derivation B Γ (unary (unitAuxSyntax V TV) (suc z) (namedTerm 1 ty i))) →
    Nonempty (Derivation B Γ
      (unary (scratchVertices (measuredStrictCover V TV (namedMeasureBase M)) s)
        vertices (namedTerm 1 ty i))) →
    Nonempty (Derivation B Γ (memberGraph vertices (namedTerm 1 ty i)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1
