module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContinuationsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename packedBody rawConsRename packedBodyRename)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof (rawLambdaTermRename)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda singletonLambdaDispatch)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (zeroDepthInstance)
open NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof (exact_OpenBetaLambdaBody)
open NumberedWindowInternalLiteralSingletonLambdaOpenCasesProof (exact_OpenSingletonLambdaDispatchOtherTag)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1 (OpenLexicalPositiveRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1 (OpenLexicalSingletonGraph)

attribute [local irreducible] programGraph

theorem exact_SingletonLambdaContinuation (V : Program 1) (H : Program 2) (I : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg ty body : OTerm α) (goal : Formula α)
    (inserted : D B Γ (unary V (suc z) arg))
    (selected : D B Γ (unary V (suc z) (rawLambdaTerm ty body)))
    (use : OpenLexicalSingletonGraph (zeroDepthInstance (singletonLambda V H I))
      B Γ arg (rawLambdaTerm ty body) goal) :
    OpenLexicalPositiveRun I B Γ arg (suc z) body goal := by
  intro β j Δ image keep actual
  have inserted' := renameInto inserted j Δ keep
  have selected' := renameInto selected j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at inserted'
  simp only [unaryRename,sucRelabel,zRelabel,rawLambdaTermRename] at selected'
  simp only [sucRelabel,zRelabel] at actual
  have emitted := exact_OpenBetaLambdaBody V H I (arg.relabel j) (ty.relabel j) (body.relabel j)
    image inserted' selected' actual
  apply use β j Δ (rawLambdaTerm (ty.relabel j) image) keep
  simpa only [rawLambdaTermRename] using emitted

private theorem packedRename {α β : Type} (tag : Nat) (fields : List (OTerm α)) (j : α → β) :
    (rawCons (numeral tag) (packedBody fields)).relabel j =
      rawCons (numeral tag) (packedBody (fields.map (fun t => t.relabel j))) := by
  rw [rawConsRename,numeralRename,packedBodyRename]

private theorem dispatchAt (I : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (tag : Nat) (fields : List (OTerm α))
    (arg image : OTerm α) (notLambda : tag ≠ 2)
    (actual : D B Γ (programGraph I (suc image) ![arg,z,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (singletonLambdaDispatch I) (suc image)
      ![arg,z,rawCons (numeral tag) (packedBody fields)]) :=
  exact_OpenSingletonLambdaDispatchOtherTag I tag fields arg z (suc image) notLambda actual

attribute [local irreducible] rawCons packedBody singletonLambdaDispatch

theorem exact_LambdaDispatchContinuation (I : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (tag : Nat) (fields : List (OTerm α))
    (arg : OTerm α) (goal : Formula α) (notLambda : tag ≠ 2)
    (use : OpenLexicalPositiveRun (singletonLambdaDispatch I) B Γ arg z
      (rawCons (numeral tag) (packedBody fields)) goal) :
    OpenLexicalPositiveRun I B Γ arg z (rawCons (numeral tag) (packedBody fields)) goal := by
  intro β j Δ image keep actual
  have key := packedRename tag fields j
  rw [zRelabel,key] at actual
  have emitted := dispatchAt I B β Δ tag (fields.map (fun t => t.relabel j))
    (arg.relabel j) image notLambda actual
  apply use β j Δ image keep
  rw [zRelabel,key]
  exact emitted

#print axioms exact_SingletonLambdaContinuation
#print axioms exact_LambdaDispatchContinuation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContinuationsProofV1
