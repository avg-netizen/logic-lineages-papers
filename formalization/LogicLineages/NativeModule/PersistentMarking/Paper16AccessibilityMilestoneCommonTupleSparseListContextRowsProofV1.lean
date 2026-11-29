module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

/-! Exact sparse reconstruction graphs. Frozen target13346e1c8a16ca4c3e92594c5d825adf1d27b163fd53887a36ca5619bb862b60. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons z)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem stepValue (head tailOut suffix : OTerm α) :
    G B Γ sparsePrependStep (rawCons head tailOut) ![head,tailOut,suffix] := by
  apply compositionValue fieldCons ![.projection 0,.projection 1] (rawCons head tailOut)
    ![head,tailOut,suffix] ![head,tailOut]
    (NumberedWindowInternalSparsePairGraphProof.consGraph head tailOut)
  intro i
  exact Fin.cases (projectionValue (0 : Fin 3) ![head,tailOut,suffix])
    (Fin.cases (projectionValue (1 : Fin 3) ![head,tailOut,suffix]) (fun i => Fin.elim0 i)) i

theorem exact_OpenSparsePrependRows : OpenSparsePrependRows := by
  constructor
  · intro B α Γ suffix
    exact ID1Completion.InternalRawListRecursionProof.nilValue (.projection (0 : Fin 1))
      sparsePrependStep suffix ![suffix] (projectionValue (0 : Fin 1) ![suffix])
  · intro B α Γ front head tail suffix tailOut cell previous
    exact ID1Completion.InternalRawListRecursionProof.consValue (.projection (0 : Fin 1))
      sparsePrependStep front head tail tailOut (rawCons head tailOut) ![suffix]
      cell previous (stepValue head tailOut suffix)

theorem exact_FilledSlotGraph (front child tail out : OTerm α)
    (held : G B Γ sparsePrepend out ![front,rawCons child tail]) :
    G B Γ filledSlot out ![front,child,tail] := by
  apply compositionValue sparsePrepend ![.projection 0,(.composition fieldCons ![.projection 1,.projection 2])]
    out ![front,child,tail] ![front,rawCons child tail] held
  intro i
  refine Fin.cases (projectionValue (0 : Fin 3) ![front,child,tail]) ?_ i
  intro i
  obtain rfl := Fin.eq_zero i
  apply compositionValue fieldCons ![.projection 1,.projection 2] (rawCons child tail)
    ![front,child,tail] ![child,tail] (NumberedWindowInternalSparsePairGraphProof.consGraph child tail)
  intro i
  exact Fin.cases (projectionValue (1 : Fin 3) ![front,child,tail])
    (Fin.cases (projectionValue (2 : Fin 3) ![front,child,tail]) (fun i => Fin.elim0 i)) i

#print axioms exact_OpenSparsePrependRows
#print axioms exact_FilledSlotGraph
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextRowsProofV1
