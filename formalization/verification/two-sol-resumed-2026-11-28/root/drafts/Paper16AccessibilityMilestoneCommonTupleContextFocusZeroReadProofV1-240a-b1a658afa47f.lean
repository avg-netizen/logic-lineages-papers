module
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof

/-! Frozen target7e4b0256ac57410521dc51dc90bf1049f05799ab842a8a6bb11221b7efd83da1. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport valueUnique compositionRecover recursionZeroValue projectionValue)
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1 (exact_OpenContextPrefixFromLoop)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop tickStep)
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
open Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadTargetsV1
attribute [local irreducible] programGraph

set_option maxHeartbeats 800000 in
theorem exact_OpenFocusedPairParts : OpenFocusedPairParts := by
  intro B α Γ left right result goal report use
  let seed := rawCons left right
  let gate := unary (conjunction bothCells (equalField cellTail)) (suc z) seed
  have yes : D B (gate :: Γ) goal := by
    have guard : D B (gate :: Γ) gate := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have selected := successorBranchElim (conjunction bothCells (equalField cellTail)) (constantZero 1)
      (pairFields cellHead) (suc result) z ![seed] guard (addOne gate report)
    let getL := applyUnary cellHead cellHead
    let getR := applyUnary cellHead cellTail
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
    have tailL : D B Δ (unary cellHead a l) := takeUnary cellHead cellHead a (rawCons l r) l gotL lh
    have tailR : D B Δ (unary cellHead b r) := takeUnary cellHead cellTail b (rawCons l r) r gotR rh
    have passed := renameInto guard j Δ keep
    simp only [gate,seed,unaryRename,sucRelabel,zRelabel,rawConsRename] at passed
    obtain ⟨checks⟩ := conjunctionRecover bothCells (equalField cellTail) ![rawCons l r] passed
    obtain ⟨goods⟩ := conjunctionRecover (applyUnary cellGood cellHead) (applyUnary cellGood cellTail)
      ![rawCons l r] (show D B Δ (unary bothCells (suc z) (rawCons l r)) from ⟨Derivation.conjunctionLeft checks⟩)
    have goodL := takeUnary cellGood cellHead (suc z) (rawCons l r) l ⟨Derivation.conjunctionLeft goods⟩ lh
    have goodR := takeUnary cellGood cellTail (suc z) (rawCons l r) r ⟨Derivation.conjunctionRight goods⟩ rh
    let headL := applyUnary cellTail cellHead
    let headR := applyUnary cellTail cellTail
    apply programCompositionCases equalityTest ![headL,headR] (suc z) ![rawCons l r] (goal.relabel j)
      (show D B Δ (unary (equalField cellTail) (suc z) (rawCons l r)) from ⟨Derivation.conjunctionRight checks⟩)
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
    have first := takeUnary cellTail cellHead h (rawCons l' r') l' firstHead leftOuter
    have last := takeUnary cellTail cellTail g (rawCons l' r') r' lastHead rightOuter
    have shared := outputTransport cellTail g h ![r'] (same.map symm) last
    have gl := moveReport k Ω stay cellGood (suc z) l goodL
    have gr := moveReport k Ω stay cellGood (suc z) r goodR
    simp only [sucRelabel,zRelabel] at gl gr
    have tl := moveReport k Ω stay cellHead a l tailL
    have tr := moveReport k Ω stay cellHead b r tailR
    have firstShape := cellEquation l' (a.relabel k) h gl tl first
    have lastShape := cellEquation r' (b.relabel k) h gr tr shared
    have final := renameInto emitted k Ω stay
    simp only [programRename,binaryInputsRename,sucRelabel] at final
    have pairShape := consEquation (suc ((result.relabel j).relabel k)) (a.relabel k) (b.relabel k) final
    have all (f : Formula α) (mem : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ω := by
      simpa only [formulaRelabelComposition] using stay _ (keep f (List.mem_cons_of_mem _ mem))
    rw [formulaRelabelComposition]
    exact use γ (k ∘ j) Ω (a.relabel k) (b.relabel k) h all
      (by simpa only [l',l,Term.relabel_relabel] using firstShape)
      (by simpa only [r',r,Term.relabel_relabel] using lastShape)
      (by simpa only [rawCons,Term.relabel_relabel] using pairShape)
  have no : D B (gate.not :: Γ) goal := by
    have zero := conjunctionReject bothCells (equalField cellTail) ![seed]
      (show D B (gate.not :: Γ) gate.not from ⟨Derivation.hypothesis List.mem_cons_self⟩)
    have reject := zeroBranchElim (conjunction bothCells (equalField cellTail)) (constantZero 1)
      (pairFields cellHead) (suc result) ![seed] zero (addOne gate.not report)
    obtain ⟨bad⟩ := valueUnique (constantZero 1) z (suc result) ![seed] (constantZeroValue ![seed]) reject
    exact ⟨Derivation.explosion (zeroNeSuc bad)⟩
  exact byCases gate goal yes no
private theorem frontSmall {α : Type} (a b : OTerm α) :
    (Fin.cons a (![b] : Fin 1 → OTerm α) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem exact_OpenContextFocusZeroParts : OpenContextFocusZeroParts := by
  intro B α Γ left right result goal accepted use
  let seed := rawCons left right
  have atZero : D B Γ (programGraph (tickLoop skipOne) seed ![z,seed]) := by
    simpa only [tickLoop,tickStep,frontSmall] using
      recursionZeroValue (.projection 0) (tickStep skipOne) seed ![seed] (projectionValue 0 ![seed])
  have prefixReport := exact_OpenContextPrefixFromLoop B α Γ z left right seed atZero
  have direct : D B Γ (unary focusedPair (suc result) seed) := by
    apply compositionRecover focusedPair (fun _ : Fin 1 => pairedPrefix) (suc result) ![z,left,right] ![seed] accepted
    intro i
    obtain rfl := Fin.eq_zero i
    exact prefixReport
  exact exact_OpenFocusedPairParts B α Γ left right result goal direct use
#print axioms exact_OpenFocusedPairParts
#print axioms exact_OpenContextFocusZeroParts
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1
