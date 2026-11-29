module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredScratchProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1 (MeasuredTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)

/-- At a literal non-auxiliary key, the actual selected measure uses
its exact base computation. -/
def ChosenMeasureNonAux : Prop :=
  ∀ (base : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : Nat) (fields : List (OTerm α)) (m : OTerm α),
    let raw := rawCons (numeral tag) (packedBody fields)
    tag ≠ 6 → D B Γ (unary base m raw) → D B Γ (unary (chosenMeasure base) m raw)

def ChosenMeasurePlain : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : Nat) (fields : List (OTerm α)) (m : OTerm α),
    let raw := rawCons (numeral tag) (packedBody fields)
    tag ≠ 0 → tag ≠ 1 → tag ≠ 6 →
    D B Γ (unary (actualTermMeasure F) m raw) →
    D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F))) m raw)

/-- The literal ordinary, numbered, lambda and type-only keys use the
same installed selected cover, at their actual computed own grammar. -/
def OpenMeasuredPlainCover : Prop :=
  ∀ (F V TV : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (tag : Nat) (fields : List (OTerm α))
    (m d w state terms args : OTerm α),
    let raw := rawCons (numeral tag) (packedBody fields)
    let C := measuredStrictCover V TV (namedMeasureBase (actualTermMeasure F))
    tag ≠ 0 → tag ≠ 1 → tag ≠ 6 →
    D B Γ (unary (NumberedWindowInternalLiteralNormalizedAuxSyntaxProof.unitAuxSyntax V TV) (suc z) raw) →
    MeasuredTerm F s B Γ raw m d w state terms args →
    D B Γ (unary (scratchVertices C s) terms raw) ∧ D B Γ (memberGraph terms raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverTargetsV1
