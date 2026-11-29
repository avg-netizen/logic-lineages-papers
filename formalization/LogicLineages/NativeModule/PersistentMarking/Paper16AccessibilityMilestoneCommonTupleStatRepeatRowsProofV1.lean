module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSuccessorIntroductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen target 4d11e3351bccf5d029460db9ca04dcf12a39c8289fb392d995fca33f7dae1674. Exact base/successor graphs of original scan. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (recursionZeroValue projectionValue)
open ID1Completion.InternalRecursionGraphSuccessorIntroductionProof (recursionSuccessorIntroduction)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
attribute [local irreducible] programGraph

private theorem frontOne {α : Type} (a b : OTerm α) :
    (Fin.cons a (![b] : Fin 1 → OTerm α) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun noIndex => Fin.elim0 noIndex)) i
private theorem frontTwo {α : Type} (a b c : OTerm α) :
    (Fin.cons a (Fin.cons b (![c] : Fin 1 → OTerm α)) : Fin 3 → OTerm α) = ![a,b,c] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun noIndex => Fin.elim0 noIndex))) i

theorem exact_OpenStatRepeatZero : OpenStatRepeatZero := by
  intro B α Γ h
  simpa only [statRepeat,frontOne] using
    (recursionZeroValue (body := B) (Gamma := Γ) (constantZero 1)
      (consOf (.projection 2) (.projection 1)) z ![h] (constantZeroValue ![h]))

theorem exact_OpenStatRepeatStep : OpenStatRepeatStep := by
  intro B α Γ n h prior held
  let f : Program 1 := constantZero 1
  let g : Program 3 := consOf (.projection 2) (.projection 1)
  have step : D B Γ (programGraph g (rawCons h prior) ![n,prior,h]) :=
    consOfGraph (.projection 2) (.projection 1) h prior ![n,prior,h]
      (projectionValue 2 ![n,prior,h]) (projectionValue 1 ![n,prior,h])
  have previous : D B Γ (programGraph (.recursion f g) prior (Fin.cons n ![h])) := by
    simpa only [f,g,statRepeat,frontOne] using held
  have next : D B Γ (programGraph g (rawCons h prior) (Fin.cons n (Fin.cons prior ![h]))) := by
    simpa only [frontTwo] using step
  have actual : D B Γ (programGraph (.recursion f g) (rawCons h prior) (Fin.cons (suc n) ![h])) := by
    unfold programGraph at previous next ⊢
    exact recursionSuccessorIntroduction (n := 1) Γ (OrdinaryArithmetic.graphFormula f)
      (OrdinaryArithmetic.graphFormula g) (rawCons h prior) n prior ![h] previous next
  simpa only [f,g,statRepeat,frontOne] using actual
#print axioms exact_OpenStatRepeatZero
#print axioms exact_OpenStatRepeatStep
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
