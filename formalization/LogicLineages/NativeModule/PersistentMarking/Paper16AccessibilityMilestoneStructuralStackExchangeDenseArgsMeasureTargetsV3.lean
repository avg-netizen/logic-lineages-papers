module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaMeasureRowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineOpenTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions

/-! The dense physical fold of the original constructor measures. Each cons
contributes one extra node, so the original sum/max fold uses the bumped head. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalApplicationCertificateConstructors (pairOf leftOf rightOf)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransport (constant addOf)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine maximum)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualArgsMeasure actualTermMeasure)

def denseArgumentWeight (fallback : Program 1) : Program 1 :=
  applyUnary lambdaBump (actualTermMeasure fallback)

/-- The original transparent sum/max AST, with no dependency on the earlier
full source formalization. The weighted theorem uses the same AST by rfl. -/
def denseMeasureMerge : Program 2 := pairOf
  (addOf (leftOf (.projection 0)) (leftOf (.projection 1)))
  (.composition maximum ![rightOf (.projection 0),rightOf (.projection 1)])

def denseArgumentStage (weight : Program 1) : Program 2 :=
  .composition denseMeasureMerge ![.composition weight (fun _ : Fin 1 => .projection 0),.projection 1]

def denseArgumentFold (weight : Program 1) : Program 1 :=
  listRec (constant 0 0) (denseArgumentStage weight)

def denseArgsMeasure (fallback : Program 1) : Program 1 :=
  denseArgumentFold (denseArgumentWeight fallback)

def OpenBumpedMeasureMerge : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head tail bumped combined merged : OTerm α),
    D B Γ (unary lambdaBump bumped head) →
    D B Γ (programGraph chosenCombine combined ![head,tail]) →
    D B Γ (programGraph denseMeasureMerge merged ![bumped,tail]) →
    D B Γ (eqn combined merged)

def OpenDenseArgumentFoldPermutation : Prop :=
  ∀ (fallback : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b left right : OTerm α),
    D B Γ (programGraph permutation (suc z) ![a,b]) →
    D B Γ (unary (denseArgsMeasure fallback) left a) →
    D B Γ (unary (denseArgsMeasure fallback) right b) →
    D B Γ (eqn left right)

def OpenActualDenseArgsMeasure : Prop :=
  ∀ (fallback : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw scratch actual dense : OTerm α),
    D B Γ (parserGraph (suc scratch) raw) →
    D B Γ (unary (actualArgsMeasure fallback) actual raw) →
    D B Γ (unary (denseArgsMeasure fallback) dense scratch) →
    D B Γ (eqn actual dense)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
