module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalVariableSupportProof

/-! Literal nil and cons graphs of the source-identical dense fold. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransport (constant)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalVariableSupportProof (constantValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_DenseArgumentFoldNil (weight : Program 1) :
    D B Γ (unary (denseArgumentFold weight) z z) :=
  nilValue (constant 0 0) (denseArgumentStage weight) z Fin.elim0 (constantValue 0 Fin.elim0)

theorem exact_DenseArgumentFoldCons (weight : Program 1) (code key tail tailValue w out : OTerm α)
    (cell : D B Γ (programGraph consCode code ![key,tail]))
    (rest : D B Γ (unary (denseArgumentFold weight) tailValue tail))
    (head : D B Γ (unary weight w key))
    (merged : D B Γ (programGraph denseMeasureMerge out ![w,tailValue])) :
    D B Γ (unary (denseArgumentFold weight) out code) := by
  let tape : Fin 2 → OTerm α := ![key,tailValue]
  let headCall : Program 2 := .composition weight (fun _ : Fin 1 => .projection 0)
  have h : D B Γ (programGraph headCall w tape) :=
    unaryValue weight (.projection 0) w key tape head (projectionValue 0 tape)
  have step : D B Γ (programGraph (denseArgumentStage weight) out tape) :=
    binaryValue denseMeasureMerge headCall (.projection 1) out w tailValue tape merged h (projectionValue 1 tape)
  exact consValue (constant 0 0) (denseArgumentStage weight) code key tail tailValue out Fin.elim0
    cell rest step

#print axioms exact_DenseArgumentFoldNil
#print axioms exact_DenseArgumentFoldCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1
