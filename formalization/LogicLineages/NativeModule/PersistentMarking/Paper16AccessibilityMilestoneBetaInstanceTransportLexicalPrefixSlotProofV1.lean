module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename zeroSuccessorCases)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename addRelabel)
open ID1Completion.InternalOriginalOrderProof (orderCases actualOriginalOrderIntroduction congAddRight)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addSucc congSuc cancelSuc sucNeZeroApply)
open ID1Completion.InternalAdditionLawsProof (leftSuccessor)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalSlotNewest exact_LexicalSlotOlder)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1 (PositivePrefixRelation)
open Paper16AccessibilityMilestoneStructuralStackPrefixCasesProofV1
  (exact_PrefixContextZero exact_PrefixContextSucc)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotScopeProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem slotRename {β : Type} (idx ctx ty : OTerm α) (j : α → β) :
    (lexicalSlotAt idx ctx ty).relabel j = lexicalSlotAt (idx.relabel j) (ctx.relabel j) (ty.relabel j) := by
  simp only [lexicalSlotAt,programRename,tripleInputsRename,sucRelabel,zRelabel]

private theorem prefixOrderRename {β : Type} (shift : Bool) (cutoff index : OTerm α) (j : α → β) :
    (lexicalPrefixOrder shift cutoff index).relabel j =
      lexicalPrefixOrder shift (cutoff.relabel j) (index.relabel j) := by
  cases shift <;> simp only [lexicalPrefixOrder,Bool.false_eq_true,if_false,if_true,orderRename,sucRelabel]

private theorem shiftedRename {β : Type} (shift : Bool) (index amount : OTerm α) (j : α → β) :
    (lexicalShiftIndex shift index amount).relabel j =
      lexicalShiftIndex shift (index.relabel j) (amount.relabel j) := by
  cases shift <;> simp only [lexicalShiftIndex,Bool.false_eq_true,if_false,if_true,addRelabel]

private theorem moveSlot (i j src dst ty : OTerm α)
    (ei : D B Γ (eqn i j)) (ec : D B Γ (eqn src dst)) (held : D B Γ (lexicalSlotAt i src ty)) :
    D B Γ (lexicalSlotAt j dst ty) := by
  apply inputsTransport slotCheck (suc z) ![i,src,ty] ![j,dst,ty] _ held
  intro k
  exact Fin.cases ei (Fin.cases ec (Fin.cases ⟨refl ty⟩ (fun r => Fin.elim0 r))) k

private theorem belowZero (idx : OTerm α) (goal : Formula α) (impossible : D B Γ (ltF idx z)) :
    D B Γ goal := by
  apply orderCases Γ idx z goal impossible
  intro β j Δ gap _ ⟨same⟩
  simp only [zRelabel] at same
  exact ⟨Derivation.explosion (sucNeZeroApply (trans (symm (addSucc (idx.relabel j) gap)) same))⟩

private theorem cancelStrictSuccessors (idx cutoff : OTerm α)
    (order : D B Γ (ltF (suc idx) (suc cutoff))) : D B Γ (ltF idx cutoff) := by
  apply orderCases Γ (suc idx) (suc cutoff) (ltF idx cutoff) order
  intro β j Δ gap _ ⟨same⟩
  simp only [sucRelabel] at same
  rw [orderRename]
  apply actualOriginalOrderIntroduction B β Δ (idx.relabel j) (cutoff.relabel j) gap
  rw [onEquality]
  exact ⟨cancelSuc (trans (symm (leftSuccessor (idx.relabel j) (suc gap))) same)⟩

private theorem restrictOrder (shift : Bool) (idx earlier cutoff : OTerm α)
    (equal : D B Γ (eqn idx (suc earlier))) (order : D B Γ (lexicalPrefixOrder shift (suc cutoff) idx)) :
    D B Γ (lexicalPrefixOrder shift cutoff earlier) := by
  obtain ⟨he⟩ := equal
  cases shift
  · exact cancelStrictSuccessors earlier cutoff (order.map (orderLeft (suc cutoff) he))
  · exact cancelStrictSuccessors cutoff (suc earlier) (order.map (orderRight (suc cutoff) (congSuc he)))

private theorem shiftedSuccessor (shift : Bool) (idx earlier amount : OTerm α)
    (equal : D B Γ (eqn idx (suc earlier))) :
    D B Γ (eqn (suc (lexicalShiftIndex shift earlier amount)) (lexicalShiftIndex shift idx amount)) := by
  obtain ⟨he⟩ := equal
  cases shift
  · exact ⟨symm he⟩
  · exact ⟨symm (trans (congAddRight amount he) (leftSuccessor earlier amount))⟩

private theorem atMatchedHead (R : Program 2) (shift : Bool) (amount cutoff s t dom index ty : OTerm α)
    (row : D B Γ (lexicalPrefixSlotAt R shift cutoff))
    (context : D B Γ (matrixContextAt (prefixContext R) amount cutoff s t))
    (order : D B Γ (lexicalPrefixOrder shift (suc cutoff) index))
    (typed : D B Γ (lexicalSlotAt index (rawCons dom s) ty)) :
    D B Γ (lexicalSlotAt (lexicalShiftIndex shift index amount) (rawCons dom t) ty) := by
  let goal := lexicalSlotAt (lexicalShiftIndex shift index amount) (rawCons dom t) ty
  apply zeroSuccessorCases Γ index goal
  · let H := eqn index z
    have h : D B (H :: Γ) (eqn index z) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    cases shift
    · have old : D B (H :: Γ) (lexicalSlotAt z (rawCons dom s) ty) :=
        moveSlot index z (rawCons dom s) (rawCons dom s) ty h ⟨refl _⟩ (withHyp typed H)
      have agreed := (exact_LexicalSlotNewest B α (H :: Γ) dom s ty).mp old
      have newer := (exact_LexicalSlotNewest B α (H :: Γ) dom t ty).mpr agreed
      exact moveSlot z index (rawCons dom t) (rawCons dom t) ty (h.map symm) ⟨refl _⟩ newer
    · obtain ⟨h⟩ := h
      have zeroCase := (withHyp order H).map (orderRight (suc cutoff) (congSuc h))
      exact belowZero cutoff goal (cancelStrictSuccessors cutoff z zeroCase)
  · intro β j Δ pred keep different
    let n := cutoff.relabel j
    let a := amount.relabel j
    let d := dom.relabel j
    let x := s.relabel j
    let y := t.relabel j
    let i := index.relabel j
    let ty' := ty.relabel j
    have prev := renameInto row j Δ keep
    have prior := renameInto order j Δ keep
    have found := renameInto typed j Δ keep
    have matched := renameInto context j Δ keep
    simp only [prefixSlotRowRename] at prev
    simp only [prefixOrderRename,sucRelabel] at prior
    simp only [slotRename,rawConsRename] at found
    simp only [matrixContextAt,programRename,NumberedWindowInternalSparseFieldParserOpenSyntaxProof.quadInputsRename,
      sucRelabel,zRelabel] at matched
    have old := moveSlot i (suc pred) (rawCons d x) (rawCons d x) ty' different ⟨refl _⟩ found
    have tailSlot := (exact_LexicalSlotOlder B β Δ pred d x ty').mp old
    have tailOrder := restrictOrder shift i pred n different prior
    have changed := exact_PrefixSlotRowUse R shift n a x y pred ty' prev matched tailOrder tailSlot
    have next := (exact_LexicalSlotOlder B β Δ (lexicalShiftIndex shift pred a) d y ty').mpr changed
    simp only [goal,slotRename,shiftedRename,rawConsRename]
    exact moveSlot (suc (lexicalShiftIndex shift pred a)) (lexicalShiftIndex shift i a)
      (rawCons d y) (rawCons d y) ty' (shiftedSuccessor shift i pred a different) ⟨refl _⟩ next

private theorem advance (R : Program 2) (shift : Bool) (positive : PositivePrefixRelation R)
    (amount cutoff src dst index ty : OTerm α)
    (row : D B Γ (lexicalPrefixSlotAt R shift cutoff))
    (context : D B Γ (matrixContextAt (prefixContext R) amount (suc cutoff) src dst))
    (order : D B Γ (lexicalPrefixOrder shift (suc cutoff) index))
    (typed : D B Γ (lexicalSlotAt index src ty)) :
    D B Γ (lexicalSlotAt (lexicalShiftIndex shift index amount) dst ty) := by
  let goal := lexicalSlotAt (lexicalShiftIndex shift index amount) dst ty
  apply exact_PrefixContextSucc R positive B α Γ amount cutoff src dst goal context
  intro β j Δ dom s t keep source destination matched
  let n := cutoff.relabel j
  let i := index.relabel j
  let a := amount.relabel j
  let ty' := ty.relabel j
  have row' := renameInto row j Δ keep
  have order' := renameInto order j Δ keep
  have typed' := renameInto typed j Δ keep
  simp only [prefixSlotRowRename] at row'
  simp only [prefixOrderRename,sucRelabel] at order'
  simp only [slotRename] at typed'
  have framed := moveSlot i i (src.relabel j) (rawCons dom s) ty' ⟨refl _⟩ source typed'
  have advanced := atMatchedHead R shift a n s t dom i ty' row' matched order' framed
  simp only [goal,slotRename,shiftedRename]
  exact moveSlot _ _ (rawCons dom t) (dst.relabel j) ty' ⟨refl _⟩ (destination.map symm) advanced

private theorem rowFor (R : Program 2) (shift : Bool) (positive : PositivePrefixRelation R)
    (zeroCase : ∀ (β : Type) (Δ : List (Formula β)) (input src dst index ty : OTerm β),
      D B Δ (matrixContextAt (prefixContext R) input z src dst) →
      D B Δ (lexicalPrefixOrder shift z index) →
      D B Δ (lexicalSlotAt index src ty) →
      D B Δ (lexicalSlotAt (lexicalShiftIndex shift index input) dst ty))
    (cutoff : OTerm α) : D B Γ (lexicalPrefixSlotAt R shift cutoff) := by
  apply exact_PrefixSlotCutoffInduction R shift cutoff
  · intro β Δ
    apply exact_PrefixSlotRowIntro R shift (z : OTerm β)
    intro γ j Ξ v _
    simp only [zRelabel]
    let premise := matrixContextAt (prefixContext R) (v 0) z (v 1) (v 2) ⊓
      (lexicalPrefixOrder shift z (v 3) ⊓ lexicalSlotAt (v 3) (v 1) (v 4))
    have observe : D B (premise :: Ξ) premise := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨done⟩ := zeroCase γ (premise :: Ξ) (v 0) (v 1) (v 2) (v 3) (v 4)
      (andLeft observe) (andLeft (andRight observe)) (andRight (andRight observe))
    exact ⟨Derivation.implicationIntroduction done⟩
  · intro β Δ n prev
    apply exact_PrefixSlotRowIntro R shift (suc n)
    intro γ j Ξ v keep
    simp only [sucRelabel]
    let n' := n.relabel j
    let premise := matrixContextAt (prefixContext R) (v 0) (suc n') (v 1) (v 2) ⊓
      (lexicalPrefixOrder shift (suc n') (v 3) ⊓ lexicalSlotAt (v 3) (v 1) (v 4))
    have observe : D B (premise :: Ξ) premise := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have prev' := withHyp (renameInto prev j Ξ keep) premise
    simp only [prefixSlotRowRename] at prev'
    obtain ⟨done⟩ := advance R shift positive (v 0) n' (v 1) (v 2) (v 3) (v 4) prev'
      (andLeft observe) (andLeft (andRight observe)) (andRight (andRight observe))
    exact ⟨Derivation.implicationIntroduction done⟩

theorem exact_OpenLexicalProtectedPrefixSlot (R : Program 2) (positive : PositivePrefixRelation R) :
    OpenLexicalProtectedPrefixSlot R := by
  intro B α Γ input cutoff src dst index ty context order typed
  have row : D B Γ (lexicalPrefixSlotAt R false cutoff) := rowFor R false positive
    (fun β Δ i x y n t _ small _ => belowZero n (lexicalSlotAt n y t) small) cutoff
  exact exact_PrefixSlotRowUse R false cutoff input src dst index ty row context order typed

theorem exact_OpenLexicalExposedPrefixSlot (R : Program 2) (positive : PositivePrefixRelation R)
    (tail : OpenLexicalExposedTailSlots R) : OpenLexicalExposedPrefixSlot R := by
  intro B α Γ input cutoff src dst index ty context order typed
  have row : D B Γ (lexicalPrefixSlotAt R true cutoff) := rowFor R true positive
    (fun β Δ i x y n t checked _ held =>
      tail B β Δ i x y n t (exact_PrefixContextZero R B β Δ i x y checked) held) cutoff
  exact exact_PrefixSlotRowUse R true cutoff input src dst index ty row context order typed

#print axioms exact_OpenLexicalProtectedPrefixSlot
#print axioms exact_OpenLexicalExposedPrefixSlot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotProofV1
