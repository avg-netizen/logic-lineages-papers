module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesProofV1 (exact_OpenConstructorFrameNodes)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1 (exact_OpenLiteralFrameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fiveList {δ : Type} (xs : List δ) (size : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  cases xs with
  | nil => simp at size
  | cons a xs =>
    cases xs with
    | nil => simp at size
    | cons b xs =>
      cases xs with
      | nil => simp at size
      | cons c xs =>
        cases xs with
        | nil => simp at size
        | cons d xs =>
          cases xs with
          | nil => simp at size
          | cons e xs =>
            have empty : xs = [] := by simpa using size
            subst xs
            exact ⟨a,b,c,d,e,rfl⟩

private theorem finish (Ann : Program 1) (slot : Nat) (numbered extras : Bool)
    (q w r a b head written stamp fixedField left right : OTerm α) (goal : Formula α)
    (source : D B Γ (eqn q (slotParent numbered extras head written stamp fixedField left)))
    (target : D B Γ (eqn r (slotParent numbered extras head written stamp fixedField right)))
    (leftRead : D B Γ (programGraph (frameSlot slot 0) left ![q,w,r]))
    (rightRead : D B Γ (programGraph (frameSlot slot 2) right ![q,w,r]))
    (pair : D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q,w,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (position : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (slotParent numbered extras (head.relabel j) (written.relabel j)
        (stamp.relabel j) (fixedField.relabel j) (left.relabel j))) →
      D B Δ (eqn (r.relabel j) (slotParent numbered extras (head.relabel j) (written.relabel j)
        (stamp.relabel j) (fixedField.relabel j) (right.relabel j))) →
      D B Δ (programGraph (typedFocus Ann) (rawCons (a.relabel j) (b.relabel j))
        ![position,left.relabel j,right.relabel j]) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCases (frameSlot 0 1) ![q,w,r] goal
  intro β j Δ position keep selected
  rw [tripleInputsRename] at selected
  have lhs := renameInto leftRead j Δ keep
  have rhs := renameInto rightRead j Δ keep
  have focused := renameInto pair j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at lhs rhs focused
  let reads := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  have columns (i : Fin 3) : D B Δ (programGraph (reads i)
      ((![position,left.relabel j,right.relabel j] : Fin 3 → OTerm β) i)
      ![q.relabel j,w.relabel j,r.relabel j]) :=
    Fin.cases selected (Fin.cases lhs (Fin.cases rhs (fun noIndex => Fin.elim0 noIndex))) i
  have actual := compositionRecover (typedFocus Ann) reads (rawCons (a.relabel j) (b.relabel j))
    ![q.relabel j,w.relabel j,r.relabel j] ![position,left.relabel j,right.relabel j] focused columns
  have source' := renameInto source j Δ keep
  have target' := renameInto target j Δ keep
  simp only [eqnRelabel,slotParentRename] at source' target'
  exact use β j Δ position keep source' target' actual

set_option maxHeartbeats 900000 in
theorem exact_OpenTypedConstructorLiteralParts : OpenTypedConstructorLiteralParts := by
  intro Ann tag head arity slot kept kind B α Γ q w r a b goal fields pair use
  rcases kind with ordinary | baseCase | extrasCase
  · simp only [Prod.mk.injEq] at ordinary
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ordinary
    apply exact_OpenConstructorFrameNodes 4 2 [0] B α Γ q w r goal fields
    intro β j Δ ls rs keep lengthL lengthR source target sourceReports targetReports same
    obtain ⟨headL,movingL,rfl⟩ := List.length_eq_two.mp lengthL
    obtain ⟨headR,movingR,rfl⟩ := List.length_eq_two.mp lengthR
    have eq0 : D B Δ (eqn headL headR) := same 0 (by simp) (by simp) (by simp)
    obtain ⟨packed⟩ := exact_PackedEndpointCongruence B β Δ 4 [headR,movingR] [headL,movingR]
      (.cons (eq0.map symm) (.cons ⟨refl movingR⟩ .nil))
    have changed := target.map (fun d => trans d packed)
    have source' : D B Δ (eqn (q.relabel j)
        (slotParent false false headL z z z movingL)) := source
    have target' : D B Δ (eqn (r.relabel j)
        (slotParent false false headL z z z movingR)) := changed
    have leftRead := exact_OpenLiteralFrameSlot B β Δ ![q.relabel j,w.relabel j,r.relabel j] 0
      [headL,movingL] 1 (by simp) sourceReports
    have rightRead := exact_OpenLiteralFrameSlot B β Δ ![q.relabel j,w.relabel j,r.relabel j] 2
      [headR,movingR] 1 (by simp) targetReports
    have pairHere := renameInto pair j Δ keep
    simp only [programRename,tripleInputsRename,rawConsRename] at pairHere
    apply finish Ann 1 false false (q.relabel j) (w.relabel j) (r.relabel j)
      (a.relabel j) (b.relabel j) headL z z z movingL movingR (goal.relabel j)
      source' target' leftRead rightRead pairHere
    intro γ k Ω position stay sourceHere targetHere focusHere
    let m := k ∘ j
    have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
    have result := use false false γ m Ω (headL.relabel k) (z.relabel k)
      (z.relabel k) (z.relabel k) position (movingL.relabel k) (movingR.relabel k) rfl retained
      (by simpa only [m,Term.relabel_relabel] using sourceHere)
      (by simpa only [m,Term.relabel_relabel] using targetHere)
      (by simpa only [m,Term.relabel_relabel] using focusHere)
    simpa only [m,formulaRelabelComposition] using result
  · simp only [Prod.mk.injEq] at baseCase
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := baseCase
    apply exact_OpenConstructorFrameNodes 5 5 [0,1,2,4] B α Γ q w r goal fields
    intro β j Δ ls rs keep lengthL lengthR source target sourceReports targetReports same
    obtain ⟨headL,wtL,stL,baseL,extraL,rfl⟩ := fiveList ls lengthL
    obtain ⟨headR,wtR,stR,baseR,extraR,rfl⟩ := fiveList rs lengthR
    have eq0 : D B Δ (eqn headL headR) := same 0 (by simp) (by simp) (by simp)
    have eq1 : D B Δ (eqn wtL wtR) := same 1 (by simp) (by simp) (by simp)
    have eq2 : D B Δ (eqn stL stR) := same 2 (by simp) (by simp) (by simp)
    have eq4 : D B Δ (eqn extraL extraR) := same 4 (by simp) (by simp) (by simp)
    obtain ⟨packed⟩ := exact_PackedEndpointCongruence B β Δ 5 [headR,wtR,stR,baseR,extraR] [headL,wtL,stL,baseR,extraL]
      (.cons (eq0.map symm) (.cons (eq1.map symm) (.cons (eq2.map symm) (.cons ⟨refl baseR⟩ (.cons (eq4.map symm) .nil)))))
    have changed := target.map (fun d => trans d packed)
    have source' : D B Δ (eqn (q.relabel j)
        (slotParent true false headL wtL stL extraL baseL)) := source
    have target' : D B Δ (eqn (r.relabel j)
        (slotParent true false headL wtL stL extraL baseR)) := changed
    have leftRead := exact_OpenLiteralFrameSlot B β Δ ![q.relabel j,w.relabel j,r.relabel j] 0
      [headL,wtL,stL,baseL,extraL] 3 (by simp) sourceReports
    have rightRead := exact_OpenLiteralFrameSlot B β Δ ![q.relabel j,w.relabel j,r.relabel j] 2
      [headR,wtR,stR,baseR,extraR] 3 (by simp) targetReports
    have pairHere := renameInto pair j Δ keep
    simp only [programRename,tripleInputsRename,rawConsRename] at pairHere
    apply finish Ann 3 true false (q.relabel j) (w.relabel j) (r.relabel j)
      (a.relabel j) (b.relabel j) headL wtL stL extraL baseL baseR (goal.relabel j)
      source' target' leftRead rightRead pairHere
    intro γ k Ω position stay sourceHere targetHere focusHere
    let m := k ∘ j
    have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
    have result := use true false γ m Ω (headL.relabel k) (wtL.relabel k)
      (stL.relabel k) (extraL.relabel k) position (baseL.relabel k) (baseR.relabel k) rfl retained
      (by simpa only [m,Term.relabel_relabel] using sourceHere)
      (by simpa only [m,Term.relabel_relabel] using targetHere)
      (by simpa only [m,Term.relabel_relabel] using focusHere)
    simpa only [m,formulaRelabelComposition] using result
  · simp only [Prod.mk.injEq] at extrasCase
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := extrasCase
    apply exact_OpenConstructorFrameNodes 5 5 [0,1,2,3] B α Γ q w r goal fields
    intro β j Δ ls rs keep lengthL lengthR source target sourceReports targetReports same
    obtain ⟨headL,wtL,stL,baseL,extraL,rfl⟩ := fiveList ls lengthL
    obtain ⟨headR,wtR,stR,baseR,extraR,rfl⟩ := fiveList rs lengthR
    have eq0 : D B Δ (eqn headL headR) := same 0 (by simp) (by simp) (by simp)
    have eq1 : D B Δ (eqn wtL wtR) := same 1 (by simp) (by simp) (by simp)
    have eq2 : D B Δ (eqn stL stR) := same 2 (by simp) (by simp) (by simp)
    have eq3 : D B Δ (eqn baseL baseR) := same 3 (by simp) (by simp) (by simp)
    obtain ⟨packed⟩ := exact_PackedEndpointCongruence B β Δ 5 [headR,wtR,stR,baseR,extraR] [headL,wtL,stL,baseL,extraR]
      (.cons (eq0.map symm) (.cons (eq1.map symm) (.cons (eq2.map symm) (.cons (eq3.map symm) (.cons ⟨refl extraR⟩ .nil)))))
    have changed := target.map (fun d => trans d packed)
    have source' : D B Δ (eqn (q.relabel j)
        (slotParent true true headL wtL stL baseL extraL)) := source
    have target' : D B Δ (eqn (r.relabel j)
        (slotParent true true headL wtL stL baseL extraR)) := changed
    have leftRead := exact_OpenLiteralFrameSlot B β Δ ![q.relabel j,w.relabel j,r.relabel j] 0
      [headL,wtL,stL,baseL,extraL] 4 (by simp) sourceReports
    have rightRead := exact_OpenLiteralFrameSlot B β Δ ![q.relabel j,w.relabel j,r.relabel j] 2
      [headR,wtR,stR,baseR,extraR] 4 (by simp) targetReports
    have pairHere := renameInto pair j Δ keep
    simp only [programRename,tripleInputsRename,rawConsRename] at pairHere
    apply finish Ann 4 true true (q.relabel j) (w.relabel j) (r.relabel j)
      (a.relabel j) (b.relabel j) headL wtL stL baseL extraL extraR (goal.relabel j)
      source' target' leftRead rightRead pairHere
    intro γ k Ω position stay sourceHere targetHere focusHere
    let m := k ∘ j
    have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
    have result := use true true γ m Ω (headL.relabel k) (wtL.relabel k)
      (stL.relabel k) (baseL.relabel k) position (extraL.relabel k) (extraR.relabel k) rfl retained
      (by simpa only [m,Term.relabel_relabel] using sourceHere)
      (by simpa only [m,Term.relabel_relabel] using targetHere)
      (by simpa only [m,Term.relabel_relabel] using focusHere)
    simpa only [m,formulaRelabelComposition] using result
#print axioms exact_OpenTypedConstructorLiteralParts
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsProofV1
