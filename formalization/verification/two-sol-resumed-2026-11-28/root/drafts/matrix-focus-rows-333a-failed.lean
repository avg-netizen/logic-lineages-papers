module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof

/-! Frozen fcef5621fdaccffabfb782034adcd1a04c59b4c2568fc38b3a390d9c099e3758.
Rebuild the very same physical one-hole lists from actual matrix outputs. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (valueUnique equalEqn)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneCommonTupleContextFocusForwardProofV1 (exact_OpenContextFocusHere exact_OpenContextFocusSkip)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem retape (p : Program 3) (out position left right nextLeft nextRight : OTerm α)
    (l : D B Γ (eqn left nextLeft)) (r : D B Γ (eqn right nextRight))
    (held : D B Γ (programGraph p out ![position,left,right])) :
    D B Γ (programGraph p out ![position,nextLeft,nextRight]) := by
  apply graphInputTransport B α 3 Γ (OrdinaryArithmetic.graphFormula p) out
    ![position,left,right] ![position,nextLeft,nextRight] _ held
  intro i
  rw [equalEqn]
  exact Fin.cases ⟨refl position⟩ (Fin.cases l (Fin.cases r (fun noIndex => Fin.elim0 noIndex))) i

theorem exact_OpenMatrixFocusHere : OpenMatrixFocusHere := by
  intro bound B α Γ input depth a b tail ma mb mt left right aRun bRun tailRun leftRun rightRun
  have lhs := exact_MatrixProjectedCons bound B α Γ input depth a tail ma mt aRun tailRun
  have rhs := exact_MatrixProjectedCons bound B α Γ input depth b tail mb mt bRun tailRun
  have le := valueUnique (matrixArgumentValue bound) (rawCons ma mt) left ![input,depth,rawCons a tail] lhs leftRun
  have re := valueUnique (matrixArgumentValue bound) (rawCons mb mt) right ![input,depth,rawCons b tail] rhs rightRun
  exact retape contextFocus (rawCons ma mb) z (rawCons ma mt) (rawCons mb mt) left right le re
    (exact_OpenContextFocusHere B α Γ ma mb mt)

theorem exact_OpenMatrixFocusSkip : OpenMatrixFocusSkip := by
  intro bound B α Γ input depth head position left right mh ml mr mappedLeft mappedRight out
    headRun leftRun rightRun wholeLeft wholeRight focus
  have lhs := exact_MatrixProjectedCons bound B α Γ input depth head left mh ml headRun leftRun
  have rhs := exact_MatrixProjectedCons bound B α Γ input depth head right mh mr headRun rightRun
  have le := valueUnique (matrixArgumentValue bound) (rawCons mh ml) mappedLeft
    ![input,depth,rawCons head left] lhs wholeLeft
  have re := valueUnique (matrixArgumentValue bound) (rawCons mh mr) mappedRight
    ![input,depth,rawCons head right] rhs wholeRight
  exact retape contextFocus out (suc position) (rawCons mh ml) (rawCons mh mr) mappedLeft mappedRight le re
    (exact_OpenContextFocusSkip B α Γ mh position ml mr out focus)
#print axioms exact_OpenMatrixFocusHere
#print axioms exact_OpenMatrixFocusSkip
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusRowsProofV1
