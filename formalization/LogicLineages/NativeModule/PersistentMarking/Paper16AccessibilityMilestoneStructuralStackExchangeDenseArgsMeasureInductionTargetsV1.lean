module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Course-of-values induction on the raw sparse argument code, retaining the
actual parser report and both original measurement outputs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1 (denseArgsMeasure)

def measureFields {α : Type} (F : Program 1) (raw : OTerm α) (v : Fin 3 → OTerm α) : Formula α :=
  parserGraph (suc (v 0)) raw ⊓
    (unary (actualArgsMeasure F) (v 1) raw ⊓ unary (denseArgsMeasure F) (v 2) (v 0))

def measureLaw {α : Type} (F : Program 1) (raw : OTerm α) (v : Fin 3 → OTerm α) : Formula α :=
  (measureFields F raw v).imp (eqn (v 1) (v 2))

def measureBody {α : Type} (F : Program 1) (raw : OTerm α) : Formula (α ⊕ Fin 3) :=
  measureLaw F (raw.relabel Sum.inl) (fun i => .var (.inr i))

def measureAt {α : Type} (F : Program 1) (raw : OTerm α) : Formula α :=
  allBlock (measureBody F raw)

def measurePredicate {α : Type} (F : Program 1) : Formula (α ⊕ Fin 1) :=
  measureAt F (.var (.inr 0))

def measureBelow {α : Type} (F : Program 1) (raw : OTerm α) : Formula α :=
  below (measurePredicate F) raw

def DenseArgsMeasureStep : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw scratch actual dense : OTerm α),
    D B Γ (measureBelow F raw) →
    D B Γ (parserGraph (suc scratch) raw) →
    D B Γ (unary (actualArgsMeasure F) actual raw) →
    D B Γ (unary (denseArgsMeasure F) dense scratch) →
    D B Γ (eqn actual dense)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionTargetsV1
