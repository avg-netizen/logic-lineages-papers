module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets

/-! Both physical measure columns on literal structural exchange and the
actual chosen term measure on the nonauxiliary roots entering measured E. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualArgsMeasure actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def physicalMeasure (F : Program 1) (terms : Bool) : Program 1 :=
  if terms then actualTermMeasure F else actualArgsMeasure F

def exchangeMeasureFields {α : Type} (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (key : OTerm α) (v : Fin 4 → OTerm α) : Formula α :=
  eqn (pairTerm (v 0) (v 1)) key ⊓
    (unary (imageSyntax P terms) (suc z) (v 0) ⊓
      (unary (imageSyntax P terms) (suc z) (v 1) ⊓
        (programGraph (imageExchange P terms) (suc z) ![v 0,v 1] ⊓
          (unary (physicalMeasure F terms) (v 2) (v 0) ⊓ unary (physicalMeasure F terms) (v 3) (v 1)))))

def exchangeMeasureLaw {α : Type} (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (key : OTerm α) (v : Fin 4 → OTerm α) : Formula α :=
  (exchangeMeasureFields P F terms key v).imp (eqn (v 2) (v 3))

def exchangeMeasureBody {α : Type} (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (key : OTerm α) : Formula (α ⊕ Fin 4) :=
  exchangeMeasureLaw P F terms (key.relabel Sum.inl) (fun i => .var (.inr i))

def exchangeMeasureAt {α : Type} (P : ExchangeImagePrograms) (F : Program 1) (key : OTerm α) : Formula α :=
  allBlock (exchangeMeasureBody P F true key) ⊓ allBlock (exchangeMeasureBody P F false key)

def exchangeMeasurePredicate {α : Type} (P : ExchangeImagePrograms) (F : Program 1) : Formula (α ⊕ Fin 1) :=
  exchangeMeasureAt P F (.var (.inr 0))

def exchangeMeasureBelow {α : Type} (P : ExchangeImagePrograms) (F : Program 1) (key : OTerm α) : Formula α :=
  below (exchangeMeasurePredicate P F) key

def StructuralMeasureStep : Prop :=
  ∀ (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b l r : OTerm α),
    D B Γ (exchangeMeasureBelow P F (pairTerm a b)) →
    D B Γ (unary (imageSyntax P terms) (suc z) a) →
    D B Γ (unary (imageSyntax P terms) (suc z) b) →
    G B Γ (imageExchange P terms) (suc z) ![a,b] →
    D B Γ (unary (physicalMeasure F terms) l a) →
    D B Γ (unary (physicalMeasure F terms) r b) →
    D B Γ (eqn l r)

def OpenStructuralRawMeasure : Prop :=
  ∀ (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b l r : OTerm α),
    D B Γ (unary (imageSyntax P terms) (suc z) a) →
    D B Γ (unary (imageSyntax P terms) (suc z) b) →
    G B Γ (imageExchange P terms) (suc z) ![a,b] →
    D B Γ (unary (physicalMeasure F terms) l a) →
    D B Γ (unary (physicalMeasure F terms) r b) →
    D B Γ (eqn l r)

def OpenStructuralChosenNonAuxMeasure : Prop :=
  ∀ (P : ExchangeImagePrograms) (F : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b m : OTerm α),
    let M := chosenMeasure (namedMeasureBase (actualTermMeasure F))
    D B Γ (unary (imageSyntax P true) (suc z) a) →
    D B Γ (unary (imageSyntax P true) (suc z) b) →
    D B Γ (unary termShape z a) →
    G B Γ (imageExchange P true) (suc z) ![a,b] →
    D B Γ (unary M m a) →
    D B Γ (unary M m b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV1
