module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutExtendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z suc varBind nextTerm sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralEquivalenceReflexive)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchProofV1
  (exact_OpenContextFocusScratchZero exact_OpenContextFocusScratchSucc)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutExtendProofV1 (exact_OpenExtendContextFocusCut)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem useRow (i q r a b ls rs : OTerm α)
    (row : D B Γ (FocusCutRow i))
    (seen : D B Γ (FocusCutPremises i q r a b ls rs)) : D B Γ (FocusScratchCut a b ls rs) := by
  let v : Fin 6 → OTerm α := ![q,r,a,b,ls,rs]
  obtain ⟨rule⟩ := focusCutRowUse i v row
  obtain ⟨premise⟩ := seen
  exact ⟨Derivation.implicationElimination rule premise⟩

private theorem zeroRow : D B Γ (FocusCutRow (z : OTerm α)) := by
  apply focusCutRowIntro z
  intro β j Δ v _
  simp only [zRelabel,FocusCutClause]
  let seen := FocusCutPremises z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  let Ω := seen :: Δ
  have facts : Derivation B Ω seen := Derivation.hypothesis List.mem_cons_self
  have built : D B Ω (FocusScratchCut (v 2) (v 3) (v 4) (v 5)) := by
    apply exact_OpenContextFocusScratchZero B β Ω (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) _
      ⟨Derivation.conjunctionLeft facts⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight facts)⟩
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight facts)⟩
    intro γ k Θ rest _ leftCons rightCons
    rw [focusScratchCutRename]
    obtain ⟨leftCons⟩ := leftCons
    obtain ⟨rightCons⟩ := rightCons
    obtain ⟨leftPerm⟩ := exact_LiteralEquivalenceReflexive B γ Θ ((v 4).relabel k)
    obtain ⟨rightPerm⟩ := exact_LiteralEquivalenceReflexive B γ Θ ((v 5).relabel k)
    exact focusCutIntro ((v 2).relabel k) ((v 3).relabel k) ((v 4).relabel k) ((v 5).relabel k)
      rest ((v 4).relabel k) ((v 5).relabel k)
      ⟨Derivation.conjunctionIntroduction leftCons (Derivation.conjunctionIntroduction rightCons
        (Derivation.conjunctionIntroduction leftPerm rightPerm))⟩
  exact built.map Derivation.implicationIntroduction

private theorem successorRow (i : OTerm α) (earlier : D B Γ (FocusCutRow i)) :
    D B Γ (FocusCutRow (suc i)) := by
  apply focusCutRowIntro (suc i)
  intro β j Δ v keeps
  simp only [sucRelabel,FocusCutClause]
  let atIndex := i.relabel j
  let seen := FocusCutPremises (suc atIndex) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  let Ω := seen :: Δ
  have stays (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ Ω := List.mem_cons_of_mem _ (keeps p hp)
  have induction := renameInto earlier j Ω stays
  rw [focusCutRowRename] at induction
  have facts : Derivation B Ω seen := Derivation.hypothesis List.mem_cons_self
  have built : D B Ω (FocusScratchCut (v 2) (v 3) (v 4) (v 5)) := by
    apply exact_OpenContextFocusScratchSucc B β Ω atIndex (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) _
      ⟨Derivation.conjunctionLeft facts⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight facts)⟩
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight facts)⟩
    intro γ k Θ head leftTail rightTail ls rs still focus leftParser rightParser leftCons rightCons
    have row := renameInto induction k Θ still
    rw [focusCutRowRename] at row
    obtain ⟨focus⟩ := focus
    obtain ⟨leftParser⟩ := leftParser
    obtain ⟨rightParser⟩ := rightParser
    have tailCut := useRow (atIndex.relabel k) leftTail rightTail ((v 2).relabel k) ((v 3).relabel k) ls rs
      row ⟨Derivation.conjunctionIntroduction focus (Derivation.conjunctionIntroduction leftParser rightParser)⟩
    rw [focusScratchCutRename]
    exact exact_OpenExtendContextFocusCut B γ Θ head ((v 2).relabel k) ((v 3).relabel k)
      ((v 4).relabel k) ((v 5).relabel k) ls rs leftCons rightCons tailCut
  exact built.map Derivation.implicationIntroduction

theorem exact_OpenContextFocusCut : OpenContextFocusCut := by
  intro B α Γ i q r a b ls rs seen
  let theta : Formula (α ⊕ Fin 1) := FocusCutRow (.var (.inr 0))
  have start : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,focusCutRowInstantiate,varBind] using (zeroRow (B := B) (Γ := Γ))
  have step : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have next := successorRow (B := B) (Γ := theta :: Γ.map weaken)
      (.var (.inr (0 : Fin 1))) ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,focusCutRowSuccessor,nextTerm,FirstOrder.Language.Term.subst,Sum.elim_inr] using next
  obtain ⟨start⟩ := start
  obtain ⟨step⟩ := step
  have reached := Derivation.universalElimination (emb i) (natInduction theta start step)
  have row : D B Γ (FocusCutRow i) := by
    simpa only [theta,focusCutRowInstantiate,varBind] using Nonempty.intro reached
  exact useRow i q r a b ls rs row seen

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutProofV1.exact_OpenContextFocusCut
