module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSettingsGrammarGuardNumericTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalCoverSelectedGrammarWidthTargets (observed)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
  (actualTermMeasure actualArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralAdmission structuralArgsAdmission)

def measuredProgram (F : Program 1) (term : Bool) : Program 1 :=
  if term then actualTermMeasure F else actualArgsMeasure F

def occurrenceColumn {α : Type} (term : Bool) (values : Fin 6 → OTerm α) : OTerm α :=
  if term then values 4 else values 5

def measuredPayload {α : Type} (F : Program 1) (s : Settings) (term : Bool)
    (raw : OTerm α) (values : Fin 6 → OTerm α) : Formula α :=
  unary (measuredProgram F term) (values 0) raw ⊓
    (codePair (values 0) (values 1) (values 2) ⊓
      (observed (values 1) (headsTerm s α) (typesTerm s α) (values 2)
          (values 3) (values 4) (values 5) ⊓ memberGraph (occurrenceColumn term values) raw))

def measuredMatrix {α : Type} (F : Program 1) (s : Settings) (term : Bool)
    (raw : OTerm α) : Formula (α ⊕ Fin 6) :=
  measuredPayload F s term (raw.relabel Sum.inl) (fun i => .var (.inr i))

def measuredExists {α : Type} (F : Program 1) (s : Settings) (term : Bool)
    (raw : OTerm α) : Formula α :=
  block (measuredMatrix F s term raw)

def atRaw {α : Type} (F : Program 1) (s : Settings) (Term Args : Program 1) (raw : OTerm α) : Formula α :=
  ((valid Term raw).imp (measuredExists F s true raw)) ⊓
    ((valid Args raw).imp (measuredExists F s false raw))

abbrev measureMotive {α : Type} (F : Program 1) (s : Settings) (Term Args : Program 1) :
    Formula (α ⊕ Fin 1) := atRaw F s Term Args (.var (.inr 0))

def measuredBelow {α : Type} (F : Program 1) (s : Settings) (Term Args : Program 1)
    (raw : OTerm α) : Formula α := below (measureMotive F s Term Args) raw

/-- Every term or argument list accepted by the actual recursive
admission computation occurs in the original grammar at its physically
computed original depth and numeral bound. -/
def OpenConstructorMeasuredAdmission : Prop :=
  ∀ (F : Program 1) (s : Settings) (Ann TV HV : Program 1),
    GrammarTypeInclusion s →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
      D B Γ (atRaw F s (structuralAdmission s Ann TV HV) (structuralArgsAdmission s Ann TV HV) raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
