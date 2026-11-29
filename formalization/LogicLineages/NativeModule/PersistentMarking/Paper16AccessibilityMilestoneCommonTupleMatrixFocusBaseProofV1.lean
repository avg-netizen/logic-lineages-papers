module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen77523403de1676764c850ed07a307f2dae518c4dc15d9790b46c017c368710ce.
The original zero focus identifies two heads and their one common suffix. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusBaseProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport equalEqn)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open NumberedWindowInternalSparsePair (pairTerm fieldCons)
open NumberedWindowInternalSparsePairChecks (exact_OpenFieldConsInjective)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1 (exact_OpenContextFocusZeroParts)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusRowsProofV1 (exact_OpenMatrixFocusHere)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusCasesTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveLast (p : Program 3) (out input depth source target : OTerm α)
    (equal : D B Γ (eqn source target))
    (held : D B Γ (programGraph p out ![input,depth,source])) :
    D B Γ (programGraph p out ![input,depth,target]) :=
  inputsTransport p out ![input,depth,source] ![input,depth,target]
    (fun i => Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩
      (Fin.cases equal (fun noIndex => Fin.elim0 noIndex))) i) held
private theorem consCoordinates (a b x y : OTerm α)
    (equal : D B Γ (eqn (rawCons a b) (rawCons x y))) :
    D B Γ (eqn a x ⊓ eqn b y) := by
  have moved := outputTransport fieldCons (rawCons x y) (rawCons a b) ![x,y] (equal.map symm) (consGraph x y)
  have inj := exact_OpenFieldConsInjective B α (rawCons a b) a b x y
  simp only [equalEqn] at inj
  obtain ⟨first⟩ := consGraph (body := B) (Γ := Γ) a b
  obtain ⟨second⟩ := moved
  exact closedApply inj ⟨Derivation.conjunctionIntroduction first second⟩

private theorem atZero (bound : Program 3) (input depth left right a b ml mr ma mb : OTerm α)
    (focus : D B Γ (programGraph contextFocus (rawCons a b) ![z,left,right]))
    (leftRun : D B Γ (programGraph (matrixArgumentValue bound) ml ![input,depth,left]))
    (rightRun : D B Γ (programGraph (matrixArgumentValue bound) mr ![input,depth,right]))
    (aRun : D B Γ (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a]))
    (bRun : D B Γ (programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b])) :
    D B Γ (programGraph contextFocus (rawCons ma mb) ![z,ml,mr]) := by
  apply exact_OpenContextFocusZeroParts B α Γ left right (pairTerm a b) _ focus
  intro β j Δ ha hb tail keep lShape rShape coordinates
  simp only [programRename,tripleInputsRename,rawConsRename,zRelabel]
  have pairShape : D B Δ (eqn ((rawCons a b).relabel j) (rawCons ha hb)) := by
    simpa only [rawCons,sucRelabel] using coordinates
  rw [rawConsRename] at pairShape
  obtain ⟨pair⟩ := consCoordinates (a.relabel j) (b.relabel j) ha hb pairShape
  have ar := renameInto aRun j Δ keep
  have br := renameInto bRun j Δ keep
  have lr := renameInto leftRun j Δ keep
  have rr := renameInto rightRun j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at ar br lr rr
  have headA := moveLast (singletonMatrixValue bound) (suc (ma.relabel j)) (input.relabel j) (depth.relabel j)
    (a.relabel j) ha ⟨Derivation.conjunctionLeft pair⟩ ar
  have headB := moveLast (singletonMatrixValue bound) (suc (mb.relabel j)) (input.relabel j) (depth.relabel j)
    (b.relabel j) hb ⟨Derivation.conjunctionRight pair⟩ br
  have wholeL := moveLast (matrixArgumentValue bound) (ml.relabel j) (input.relabel j) (depth.relabel j)
    (left.relabel j) (rawCons ha tail) lShape lr
  have wholeR := moveLast (matrixArgumentValue bound) (mr.relabel j) (input.relabel j) (depth.relabel j)
    (right.relabel j) (rawCons hb tail) rShape rr
  apply programCases (matrixArgumentValue bound) ![input.relabel j,depth.relabel j,tail] _
  intro γ k Ω mt stay report
  simp only [programRename,tripleInputsRename,rawConsRename,zRelabel]
  rw [tripleInputsRename] at report
  have a2 := renameInto headA k Ω stay
  have b2 := renameInto headB k Ω stay
  have l2 := renameInto wholeL k Ω stay
  have r2 := renameInto wholeR k Ω stay
  simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel] at a2 b2 l2 r2
  exact exact_OpenMatrixFocusHere bound B γ Ω ((input.relabel j).relabel k) ((depth.relabel j).relabel k)
    (ha.relabel k) (hb.relabel k) (tail.relabel k) ((ma.relabel j).relabel k) ((mb.relabel j).relabel k) mt
    ((ml.relabel j).relabel k) ((mr.relabel j).relabel k) a2 b2 report l2 r2

theorem exact_OpenMatrixFocusBase : OpenMatrixFocusBase := by
  intro bound B α Γ
  apply focusRowIntro bound z
  intro β j Δ v keep
  rw [zRelabel]
  change D B Δ (focusClause bound z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
  let H := programGraph contextFocus (rawCons (v 4) (v 5)) ![z,v 2,v 3] ⊓
    (programGraph (matrixArgumentValue bound) (v 6) ![v 0,v 1,v 2] ⊓
      (programGraph (matrixArgumentValue bound) (v 7) ![v 0,v 1,v 3] ⊓
        (programGraph (singletonMatrixValue bound) (suc (v 8)) ![v 0,v 1,v 4] ⊓
          programGraph (singletonMatrixValue bound) (suc (v 9)) ![v 0,v 1,v 5])))
  have own : Derivation B (H :: Δ) H := Derivation.hypothesis List.mem_cons_self
  obtain ⟨done⟩ := atZero bound (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
    ⟨Derivation.conjunctionLeft own⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight own)⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight own))⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight own)))⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight own)))⟩
  exact ⟨Derivation.implicationIntroduction done⟩
#print axioms exact_OpenMatrixFocusBase
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusBaseProofV1
