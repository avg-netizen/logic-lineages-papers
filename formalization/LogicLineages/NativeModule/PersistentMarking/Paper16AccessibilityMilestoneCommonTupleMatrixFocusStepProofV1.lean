module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalParserSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen77523403de1676764c850ed07a307f2dae518c4dc15d9790b46c017c368710ce.
The original zero focus identifies two heads and their one common suffix. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusStepProofV1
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
open Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1 (exact_OpenContextFocusSuccessorParts)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalParserSupportProof (programsCases)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixStage)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusRowsProofV1 (exact_OpenMatrixFocusSkip)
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
private def headValue (bound : Program 3) : Program 3 :=
  .composition cellHead (fun _ : Fin 1 => selectedContextMemo (singletonMatrixStage bound))
private def query (p : Program 3) (field : Fin 5) : Program 5 :=
  .composition p ![.projection 0,.projection 1,.projection field]
private theorem queryRecover (p : Program 3) (field : Fin 5) (out : OTerm α) (xs : Fin 5 → OTerm α)
    (held : D B Γ (programGraph (query p field) out xs)) :
    D B Γ (programGraph p out ![xs 0,xs 1,xs field]) := by
  apply compositionRecover p (![.projection 0,.projection 1,.projection field] : Fin 3 → Program 5)
    out xs ![xs 0,xs 1,xs field] held
  intro i
  exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs)
    (Fin.cases (projectionValue field xs) (fun noIndex => Fin.elim0 noIndex))) i

private theorem withImages (bound : Program 3) (input depth head left right : OTerm α) (goal : Formula α)
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mh ml mr : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (singletonMatrixValue bound) (suc mh) ![input.relabel j,depth.relabel j,head.relabel j]) →
      D B Δ (programGraph (matrixArgumentValue bound) ml ![input.relabel j,depth.relabel j,left.relabel j]) →
      D B Δ (programGraph (matrixArgumentValue bound) mr ![input.relabel j,depth.relabel j,right.relabel j]) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let ps : Fin 3 → Program 5 := ![query (headValue bound) 2,query (matrixArgumentValue bound) 3,query (matrixArgumentValue bound) 4]
  let xs : Fin 5 → OTerm α := ![input,depth,head,left,right]
  apply programsCases ps xs goal
  intro β j Δ ys keep reports
  let tape : Fin 5 → OTerm β := fun i => (xs i).relabel j
  have headQuery : D B Δ (programGraph (query (headValue bound) 2) (ys 0) tape) := reports 0
  have leftQuery : D B Δ (programGraph (query (matrixArgumentValue bound) 3) (ys 1) tape) := reports 1
  have rightQuery : D B Δ (programGraph (query (matrixArgumentValue bound) 4) (ys 2) tape) := reports 2
  have h : D B Δ (programGraph (headValue bound) (ys 0) ![input.relabel j,depth.relabel j,head.relabel j]) :=
    queryRecover (headValue bound) 2 (ys 0) tape headQuery
  have l : D B Δ (programGraph (matrixArgumentValue bound) (ys 1) ![input.relabel j,depth.relabel j,left.relabel j]) :=
    queryRecover (matrixArgumentValue bound) 3 (ys 1) tape leftQuery
  have r : D B Δ (programGraph (matrixArgumentValue bound) (ys 2) ![input.relabel j,depth.relabel j,right.relabel j]) :=
    queryRecover (matrixArgumentValue bound) 4 (ys 2) tape rightQuery
  have lifted : D B Δ (programGraph (singletonMatrixValue bound) (suc (ys 0))
      ![input.relabel j,depth.relabel j,head.relabel j]) := by
    apply compositionValue .succ (fun _ : Fin 1 => headValue bound) (suc (ys 0))
      ![input.relabel j,depth.relabel j,head.relabel j] ![ys 0] (successorValue ![ys 0])
    intro i
    obtain rfl := Fin.eq_zero i
    exact h
  exact next β j Δ (ys 0) (ys 1) (ys 2) keep lifted l r

private theorem atSuccessor (bound : Program 3) (position input depth left right a b ml mr ma mb : OTerm α)
    (previous : D B Γ (focusRow bound position))
    (focus : D B Γ (programGraph contextFocus (rawCons a b) ![suc position,left,right]))
    (leftRun : D B Γ (programGraph (matrixArgumentValue bound) ml ![input,depth,left]))
    (rightRun : D B Γ (programGraph (matrixArgumentValue bound) mr ![input,depth,right]))
    (aRun : D B Γ (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a]))
    (bRun : D B Γ (programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b])) :
    D B Γ (programGraph contextFocus (rawCons ma mb) ![suc position,ml,mr]) := by
  apply exact_OpenContextFocusSuccessorParts B α Γ position left right (pairTerm a b) _ focus
  intro β j Δ head leftTail rightTail keep lShape rShape tailFocus
  simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel]
  have innerFocus : D B Δ (programGraph contextFocus ((rawCons a b).relabel j)
      ![position.relabel j,leftTail,rightTail]) := by
    simpa only [rawCons,sucRelabel] using tailFocus
  rw [rawConsRename] at innerFocus
  have before := renameInto previous j Δ keep
  rw [focusRowRename] at before
  have ar := renameInto aRun j Δ keep
  have br := renameInto bRun j Δ keep
  have lr := renameInto leftRun j Δ keep
  have rr := renameInto rightRun j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at ar br lr rr
  have wholeL := moveLast (matrixArgumentValue bound) (ml.relabel j) (input.relabel j) (depth.relabel j)
    (left.relabel j) (rawCons head leftTail) lShape lr
  have wholeR := moveLast (matrixArgumentValue bound) (mr.relabel j) (input.relabel j) (depth.relabel j)
    (right.relabel j) (rawCons head rightTail) rShape rr
  apply withImages bound (input.relabel j) (depth.relabel j) head leftTail rightTail _
  intro γ k Ω mh mappedL mappedR stay headRun tailL tailR
  simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel]
  have prior := renameInto before k Ω stay
  rw [focusRowRename] at prior
  have f := renameInto innerFocus k Ω stay
  have a2 := renameInto ar k Ω stay
  have b2 := renameInto br k Ω stay
  have l2 := renameInto wholeL k Ω stay
  have r2 := renameInto wholeR k Ω stay
  simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel] at f a2 b2 l2 r2
  let v : Fin 10 → OTerm γ := ![((input.relabel j).relabel k),((depth.relabel j).relabel k),
    leftTail.relabel k,rightTail.relabel k,((a.relabel j).relabel k),((b.relabel j).relabel k),
    mappedL,mappedR,((ma.relabel j).relabel k),((mb.relabel j).relabel k)]
  obtain ⟨rule⟩ := focusRowUse bound ((position.relabel j).relabel k) v prior
  obtain ⟨f⟩ := f
  obtain ⟨tailL'⟩ := tailL
  obtain ⟨tailR'⟩ := tailR
  obtain ⟨a2⟩ := a2
  obtain ⟨b2⟩ := b2
  have small : D B Ω (programGraph contextFocus
      (rawCons ((ma.relabel j).relabel k) ((mb.relabel j).relabel k))
      ![(position.relabel j).relabel k,mappedL,mappedR]) :=
    ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction f
      (Derivation.conjunctionIntroduction tailL' (Derivation.conjunctionIntroduction tailR'
        (Derivation.conjunctionIntroduction a2 b2))))⟩
  exact exact_OpenMatrixFocusSkip bound B γ Ω ((input.relabel j).relabel k) ((depth.relabel j).relabel k)
    (head.relabel k) ((position.relabel j).relabel k) (leftTail.relabel k) (rightTail.relabel k)
    mh mappedL mappedR ((ml.relabel j).relabel k) ((mr.relabel j).relabel k)
    (rawCons ((ma.relabel j).relabel k) ((mb.relabel j).relabel k)) headRun ⟨tailL'⟩ ⟨tailR'⟩ l2 r2 small

theorem exact_OpenMatrixFocusStep : OpenMatrixFocusStep := by
  intro bound B α Γ position previous
  apply focusRowIntro bound (suc position)
  intro β j Δ v keep
  rw [sucRelabel]
  change D B Δ (focusClause bound (suc (position.relabel j)) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
  have prior := renameInto previous j Δ keep
  rw [focusRowRename] at prior
  let H := programGraph contextFocus (rawCons (v 4) (v 5)) ![suc (position.relabel j),v 2,v 3] ⊓
    (programGraph (matrixArgumentValue bound) (v 6) ![v 0,v 1,v 2] ⊓
      (programGraph (matrixArgumentValue bound) (v 7) ![v 0,v 1,v 3] ⊓
        (programGraph (singletonMatrixValue bound) (suc (v 8)) ![v 0,v 1,v 4] ⊓
          programGraph (singletonMatrixValue bound) (suc (v 9)) ![v 0,v 1,v 5])))
  have own : Derivation B (H :: Δ) H := Derivation.hypothesis List.mem_cons_self
  obtain ⟨done⟩ := atSuccessor bound (position.relabel j) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
    (addOne H prior) ⟨Derivation.conjunctionLeft own⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight own)⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight own))⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight own)))⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight own)))⟩
  exact ⟨Derivation.implicationIntroduction done⟩
#print axioms exact_OpenMatrixFocusStep
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusStepProofV1
