module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open SourceComputabilityFormulaSupportProof (existsOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def occurrenceBody {α : Type} (bound : Program 3) (input depth source key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  let seed : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  memberGraph (source.relabel Sum.inl) seed ⊓
    programGraph (singletonMatrixValue bound) (suc (key.relabel Sum.inl))
      ![input.relabel Sum.inl,depth.relabel Sum.inl,seed]

def occurrence {α : Type} (bound : Program 3) (input depth source key : OTerm α) : Formula α :=
  existsOne (occurrenceBody bound input depth source key)

def observations {α : Type} (bound : Program 3)
    (input depth raw key source output mapped : OTerm α) : Formula α :=
  parserGraph (suc source) raw ⊓
    (programGraph (matrixArgumentValue bound) output ![input,depth,raw] ⊓
      (parserGraph (suc mapped) output ⊓ memberGraph mapped key))

def atReports {α : Type} (bound : Program 3)
    (input depth raw key source output mapped : OTerm α) : Formula α :=
  (observations bound input depth raw key source output mapped).imp
    (occurrence bound input depth source key)

def reportBody {α : Type} (bound : Program 3) (input depth raw key : OTerm α) :
    Formula (α ⊕ Fin 3) :=
  atReports bound (input.relabel Sum.inl) (depth.relabel Sum.inl) (raw.relabel Sum.inl)
    (key.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))

def everyReport {α : Type} (bound : Program 3) (input depth raw key : OTerm α) : Formula α :=
  allBlock (reportBody bound input depth raw key)

def motive {α : Type} (bound : Program 3) (input depth key : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  everyReport bound (input.relabel Sum.inl) (depth.relabel Sum.inl) (.var (.inr 0))
    (key.relabel Sum.inl)

/-- Every member of the actual parsed frame image has a source
occurrence with a physical term report at the same matrix input. -/
def MatrixRawOccurrence : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw key source output mapped : OTerm α),
    D B Γ (observations bound input depth raw key source output mapped) →
    D B Γ (occurrence bound input depth source key)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2
