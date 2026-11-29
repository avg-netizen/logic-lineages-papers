module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! Frozen target4df75b21d462031939022eac10022d3974616bd41d5ea4f4a84aa459396554d8. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue recursionZeroValue projectionValue programRename)
open ID1Completion.InternalAcceptance (conjunction branch constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralTickIterationProof (shiftLate)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1 (exact_OpenContextPrefixFromLoop exact_OpenContextPrefixToLoop)
open Paper16AccessibilityMilestoneCommonTupleContextFocusForwardTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parts (a b : OTerm α) :
    D B Γ (unary cellGood (suc z) (rawCons a b)) ∧
    D B Γ (unary cellHead a (rawCons a b)) ∧ D B Γ (unary cellTail b (rawCons a b)) := by
  obtain ⟨h⟩ := canonicalCell (body := B) (Γ := Γ) a b
  exact ⟨⟨Derivation.conjunctionLeft h⟩,
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight h)⟩,
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight h)⟩⟩

private theorem choose (test output : Program 1) (left right same a b : OTerm α)
    (goodLeft : D B Γ (unary cellGood (suc z) left))
    (goodRight : D B Γ (unary cellGood (suc z) right))
    (testLeft : D B Γ (unary test same left))
    (testRight : D B Γ (unary test same right))
    (outLeft : D B Γ (unary output a left))
    (outRight : D B Γ (unary output b right)) :
    D B Γ (unary (branch (conjunction bothCells (equalField test)) (constantZero 1) (pairFields output))
      (rawCons a b) (rawCons left right)) := by
  let source := rawCons left right
  have cells := parts (B := B) (Γ := Γ) left right
  have leftTest := makeUnary test cellHead same source left testLeft cells.2.1
  have rightTest := makeUnary test cellTail same source right testRight cells.2.2
  have both : D B Γ (unary bothCells (suc z) source) :=
    conjunctionAccept _ _ ![source]
      (makeUnary cellGood cellHead (suc z) source left goodLeft cells.2.1)
      (makeUnary cellGood cellTail (suc z) source right goodRight cells.2.2)
  have equal : D B Γ (unary (equalField test) (suc z) source) := by
    apply compositionValue equalityTest ![applyUnary test cellHead,applyUnary test cellTail] (suc z)
      ![source] ![same,same] (equalitySelf same)
    intro i
    exact Fin.cases leftTest (Fin.cases rightTest (fun j => Fin.elim0 j)) i
  have rendered : D B Γ (unary (pairFields output) (rawCons a b) source) :=
    consOfGraph (applyUnary output cellHead) (applyUnary output cellTail) a b ![source]
      (makeUnary output cellHead a source left outLeft cells.2.1)
      (makeUnary output cellTail b source right outRight cells.2.2)
  exact successorBranchIntro (conjunction bothCells (equalField test)) (constantZero 1) (pairFields output)
    (rawCons a b) z ![source] (conjunctionAccept _ _ ![source] both equal) rendered

private theorem skip (head left right : OTerm α) :
    D B Γ (unary skipOne (rawCons left right) (rawCons (rawCons head left) (rawCons head right))) :=
  choose cellHead cellTail (rawCons head left) (rawCons head right) head left right
    (parts head left).1 (parts head right).1 (parts head left).2.1 (parts head right).2.1
    (parts head left).2.2 (parts head right).2.2

private theorem here (a b tail : OTerm α) :
    D B Γ (unary focusedPair (rawCons a b) (rawCons (rawCons a tail) (rawCons b tail))) :=
  choose cellTail cellHead (rawCons a tail) (rawCons b tail) tail a b
    (parts a tail).1 (parts b tail).1 (parts a tail).2.2 (parts b tail).2.2
    (parts a tail).2.1 (parts b tail).2.1

private theorem frontSmall (a b : OTerm α) :
    (Fin.cons a (![b] : Fin 1 → OTerm α) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem exact_OpenContextFocusHere : OpenContextFocusHere := by
  intro B α Γ a b tail
  let left := rawCons a tail
  let right := rawCons b tail
  let seed := rawCons left right
  have atZero : D B Γ (programGraph (NumberedWindowInternalLiteralTickIterationMotiveProof.tickLoop skipOne) seed ![z,seed]) := by
    simpa only [NumberedWindowInternalLiteralTickIterationMotiveProof.tickLoop,
      NumberedWindowInternalLiteralTickIterationMotiveProof.tickStep,frontSmall] using
      recursionZeroValue (.projection 0) (NumberedWindowInternalLiteralTickIterationMotiveProof.tickStep skipOne)
        seed ![seed] (projectionValue 0 ![seed])
  have prefixReport := exact_OpenContextPrefixFromLoop B α Γ z left right seed atZero
  apply compositionValue focusedPair (fun _ : Fin 1 => pairedPrefix) (rawCons a b) ![z,left,right] ![seed]
    (here (B := B) (Γ := Γ) a b tail)
  intro i
  obtain rfl := Fin.eq_zero i
  exact prefixReport

theorem exact_OpenContextFocusSkip : OpenContextFocusSkip := by
  intro B α Γ head position left right out accepted
  apply programCases pairedPrefix ![position,left,right] _
  intro β j Δ state keep prefixReport
  simp only [tripleInputsRename] at prefixReport
  simp only [programRename,tripleInputsRename,sucRelabel,rawConsRename]
  let pos := position.relabel j
  let l := left.relabel j
  let r := right.relabel j
  let h := head.relabel j
  let o := out.relabel j
  have old := renameInto accepted j Δ keep
  simp only [programRename,tripleInputsRename] at old
  have selected : D B Δ (programGraph focusedPair o ![state]) := by
    apply compositionRecover focusedPair (fun _ : Fin 1 => pairedPrefix) o ![pos,l,r] ![state] old
    intro i
    obtain rfl := Fin.eq_zero i
    exact prefixReport
  have loop := exact_OpenContextPrefixToLoop B β Δ pos l r state prefixReport
  let start := rawCons (rawCons h l) (rawCons h r)
  let next := rawCons l r
  have shifted := shiftLate skipOne start next pos state (skip (B := B) (Γ := Δ) h l r) loop
  have advanced := exact_OpenContextPrefixFromLoop B β Δ (suc pos) (rawCons h l) (rawCons h r) state shifted
  apply compositionValue focusedPair (fun _ : Fin 1 => pairedPrefix) o
    ![suc pos,rawCons h l,rawCons h r] ![state] selected
  intro i
  obtain rfl := Fin.eq_zero i
  exact advanced
#print axioms exact_OpenContextFocusHere
#print axioms exact_OpenContextFocusSkip
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardProofV1
