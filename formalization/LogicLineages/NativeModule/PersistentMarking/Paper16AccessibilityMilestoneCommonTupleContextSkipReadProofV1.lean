module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof

/-! Frozen target26cbf6c964f1a76dc8719b234c9a65cacc5776477e7eda66a964c7b1d85fe591. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport valueUnique)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm zeroNeSuc)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (takeUnary moveReport unaryRename inputsRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell cellEquation)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne)
open Paper16AccessibilityMilestoneCommonTupleContextSkipReadTargetsV1
attribute [local irreducible] programGraph

set_option maxHeartbeats 800000 in
theorem exact_OpenContextSkipParts : OpenContextSkipParts := by
  intro B α Γ left right result goal report use
  let seed := rawCons left right
  let gate := unary (conjunction bothCells (equalField cellHead)) (suc z) seed
  have yes : D B (gate :: Γ) goal := by
    have guard : D B (gate :: Γ) gate := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have selected := successorBranchElim (conjunction bothCells (equalField cellHead)) (constantZero 1)
      (pairFields cellTail) (suc result) z ![seed] guard (addOne gate report)
    let getL := applyUnary cellTail cellHead
    let getR := applyUnary cellTail cellTail
    apply programCompositionCases fieldCons (Fin.cons getL (Fin.cons getR Fin.elim0)) (suc result) ![seed] goal selected
    intro β j values Δ keep emitted tails
    let l := left.relabel j
    let r := right.relabel j
    let a := values 0
    let b := values 1
    have view : (![a,b] : Fin 2 → OTerm β) = values := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i
    rw [← view] at emitted
    have outer := canonicalCell (body := B) (Γ := Δ) l r
    obtain ⟨outer⟩ := outer
    have lh : D B Δ (unary cellHead l (rawCons l r)) := ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight outer)⟩
    have rh : D B Δ (unary cellTail r (rawCons l r)) := ⟨Derivation.conjunctionRight (Derivation.conjunctionRight outer)⟩
    have gotL := tails 0
    have gotR := tails 1
    simp only [seed,inputsRename,rawConsRename] at gotL gotR
    have tailL : D B Δ (unary cellTail a l) := takeUnary cellTail cellHead a (rawCons l r) l gotL lh
    have tailR : D B Δ (unary cellTail b r) := takeUnary cellTail cellTail b (rawCons l r) r gotR rh
    have passed := renameInto guard j Δ keep
    simp only [gate,seed,unaryRename,sucRelabel,zRelabel,rawConsRename] at passed
    obtain ⟨checks⟩ := conjunctionRecover bothCells (equalField cellHead) ![rawCons l r] passed
    obtain ⟨goods⟩ := conjunctionRecover (applyUnary cellGood cellHead) (applyUnary cellGood cellTail)
      ![rawCons l r] (show D B Δ (unary bothCells (suc z) (rawCons l r)) from ⟨Derivation.conjunctionLeft checks⟩)
    have goodL := takeUnary cellGood cellHead (suc z) (rawCons l r) l ⟨Derivation.conjunctionLeft goods⟩ lh
    have goodR := takeUnary cellGood cellTail (suc z) (rawCons l r) r ⟨Derivation.conjunctionRight goods⟩ rh
    let headL := applyUnary cellHead cellHead
    let headR := applyUnary cellHead cellTail
    apply programCompositionCases equalityTest ![headL,headR] (suc z) ![rawCons l r] (goal.relabel j)
      (show D B Δ (unary (equalField cellHead) (suc z) (rawCons l r)) from ⟨Derivation.conjunctionRight checks⟩)
    intro γ k heads Ω stay compared columns
    let h := heads 0
    let g := heads 1
    have headView : (![h,g] : Fin 2 → OTerm γ) = heads := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i
    rw [← headView,sucRelabel,zRelabel] at compared
    have same := equalityOfAcceptance h g compared
    let l' := l.relabel k
    let r' := r.relabel k
    obtain ⟨nodes⟩ := canonicalCell (body := B) (Γ := Ω) l' r'
    have leftOuter : D B Ω (unary cellHead l' (rawCons l' r')) := ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight nodes)⟩
    have rightOuter : D B Ω (unary cellTail r' (rawCons l' r')) := ⟨Derivation.conjunctionRight (Derivation.conjunctionRight nodes)⟩
    have firstHead := columns 0
    have lastHead := columns 1
    simp only [inputsRename,rawConsRename] at firstHead lastHead
    have first := takeUnary cellHead cellHead h (rawCons l' r') l' firstHead leftOuter
    have last := takeUnary cellHead cellTail g (rawCons l' r') r' lastHead rightOuter
    have shared := outputTransport cellHead g h ![r'] (same.map symm) last
    have gl := moveReport k Ω stay cellGood (suc z) l goodL
    have gr := moveReport k Ω stay cellGood (suc z) r goodR
    simp only [sucRelabel,zRelabel] at gl gr
    have tl := moveReport k Ω stay cellTail a l tailL
    have tr := moveReport k Ω stay cellTail b r tailR
    have firstShape := cellEquation l' h (a.relabel k) gl first tl
    have lastShape := cellEquation r' h (b.relabel k) gr shared tr
    have final := renameInto emitted k Ω stay
    simp only [programRename,binaryInputsRename,sucRelabel] at final
    have pairShape := consEquation (suc ((result.relabel j).relabel k)) (a.relabel k) (b.relabel k) final
    have all (f : Formula α) (mem : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ω := by
      simpa only [formulaRelabelComposition] using stay _ (keep f (List.mem_cons_of_mem _ mem))
    rw [formulaRelabelComposition]
    exact use γ (k ∘ j) Ω h (a.relabel k) (b.relabel k) all
      (by simpa only [l',l,Term.relabel_relabel] using firstShape)
      (by simpa only [r',r,Term.relabel_relabel] using lastShape)
      (by simpa only [rawCons,Term.relabel_relabel] using pairShape)
  have no : D B (gate.not :: Γ) goal := by
    have zero := conjunctionReject bothCells (equalField cellHead) ![seed]
      (show D B (gate.not :: Γ) gate.not from ⟨Derivation.hypothesis List.mem_cons_self⟩)
    have reject := zeroBranchElim (conjunction bothCells (equalField cellHead)) (constantZero 1)
      (pairFields cellTail) (suc result) ![seed] zero (addOne gate.not report)
    obtain ⟨bad⟩ := valueUnique (constantZero 1) z (suc result) ![seed] (constantZeroValue ![seed]) reject
    exact ⟨Derivation.explosion (zeroNeSuc bad)⟩
  exact byCases gate goal yes no
#print axioms exact_OpenContextSkipParts
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadProofV1
