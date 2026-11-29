module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Deleting the actual successful last occurrence splits off its measured weight. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3

def eraseFields {α : Type} (weight : Program 1) (raw : OTerm α) (v : Fin 6 → OTerm α) : Formula α :=
  programGraph state (v 1) ![raw,v 0] ⊓
    (codePair (v 1) (suc z) (v 2) ⊓
      (unary (denseArgumentFold weight) (v 3) raw ⊓
        (unary (denseArgumentFold weight) (v 4) (v 2) ⊓ unary weight (v 5) (v 0))))

def eraseLaw {α : Type} (weight : Program 1) (raw : OTerm α) (v : Fin 6 → OTerm α) : Formula α :=
  (eraseFields weight raw v).imp (programGraph denseMeasureMerge (v 3) ![v 5,v 4])

def eraseBody {α : Type} (weight : Program 1) (raw : OTerm α) : Formula (α ⊕ Fin 6) :=
  eraseLaw weight (raw.relabel Sum.inl) (fun i => .var (.inr i))

def eraseAt {α : Type} (weight : Program 1) (raw : OTerm α) : Formula α :=
  allBlock (eraseBody weight raw)

def eraseMotive {α : Type} (weight : Program 1) : Formula (α ⊕ Fin 1) :=
  eraseAt weight (.var (.inr 0))

def eraseBelow {α : Type} (weight : Program 1) (raw : OTerm α) : Formula α :=
  below (eraseMotive weight) raw

def DenseWeightedEraseStep : Prop :=
  ∀ (weight : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw needle acc rest total remaining w : OTerm α),
    D B Γ (eraseBelow weight raw) →
    D B Γ (programGraph state acc ![raw,needle]) → D B Γ (codePair acc (suc z) rest) →
    D B Γ (unary (denseArgumentFold weight) total raw) →
    D B Γ (unary (denseArgumentFold weight) remaining rest) →
    D B Γ (unary weight w needle) →
    D B Γ (programGraph denseMeasureMerge total ![w,remaining])

def OpenDenseWeightedErase : Prop :=
  ∀ (weight : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw needle acc rest total remaining w : OTerm α),
    D B Γ (programGraph state acc ![raw,needle]) → D B Γ (codePair acc (suc z) rest) →
    D B Γ (unary (denseArgumentFold weight) total raw) →
    D B Γ (unary (denseArgumentFold weight) remaining rest) →
    D B Γ (unary weight w needle) →
    D B Γ (programGraph denseMeasureMerge total ![w,remaining])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1
