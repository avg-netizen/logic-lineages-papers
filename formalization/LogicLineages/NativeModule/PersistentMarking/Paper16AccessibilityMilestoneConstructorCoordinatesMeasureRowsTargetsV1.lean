module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedMeasureCombineTargets (numberedJoin)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
  (actualTermMeasure actualArgsMeasure)

def OpenOrdinaryMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head args m out : OTerm α),
    D B Γ (unary (actualArgsMeasure F) m args) → D B Γ (unary lambdaBump out m) →
    D B Γ (unary (actualTermMeasure F) out (ordinaryKey head args))

def OpenNumberedMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head ty label base extras ml mr out : OTerm α),
    D B Γ (unary (actualArgsMeasure F) ml base) → D B Γ (unary (actualArgsMeasure F) mr extras) →
    D B Γ (programGraph numberedJoin out ![label,ml,mr]) →
    D B Γ (unary (actualTermMeasure F) out (numberedTerm head ty label base extras))

def OpenArgsConsMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head tail mh mt out : OTerm α),
    D B Γ (unary (actualTermMeasure F) mh head) → D B Γ (unary (actualArgsMeasure F) mt tail) →
    D B Γ (programGraph chosenCombine out ![mh,mt]) →
    D B Γ (unary (actualArgsMeasure F) out (rawCons head tail))

def OpenLambdaMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom body m out : OTerm α),
    D B Γ (unary (actualTermMeasure F) m body) → D B Γ (unary lambdaBump out m) →
    D B Γ (unary (actualTermMeasure F) out (lambdaTerm dom body))

def OpenAuxMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom cod fn arg mf ma out : OTerm α),
    D B Γ (unary (actualTermMeasure F) mf fn) → D B Γ (unary (actualTermMeasure F) ma arg) →
    D B Γ (programGraph chosenCombine out ![mf,ma]) →
    D B Γ (unary (actualTermMeasure F) out (auxiliaryTerm dom cod fn arg))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsTargetsV1
