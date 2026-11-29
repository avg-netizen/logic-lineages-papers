module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target 8129c70d44312fc94708411184781697fd5ee03689aebef5243186f5f70f506d. Genuine original object list induction. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (eqn emb bindEmbedding liftBind varBind sucSubst zSubst)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft strictTrans)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1 (exact_OpenScratchMemberCases)
open Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1 (exact_OpenDenseConsBounds)
open Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsTargetsV1

attribute [local irreducible] programGraph

private def memberBelow {α : Type} (code key : OTerm α) : Formula α :=
  (memberGraph code key).imp (ltF key code)

private theorem belowRename {α β : Type} (n k : OTerm α) (j : α → β) :
    (memberBelow n k).relabel j = memberBelow (n.relabel j) (k.relabel j) := by
  change ((memberGraph n k).relabel j).imp ((ltF k n).relabel j) = _
  rw [graphRename,orderRename]
  rfl

private theorem graphSubst {α β : Type} (n k : OTerm α) (ts : α → OTerm β) :
    (memberGraph n k).subst (fun a => emb (ts a)) = memberGraph (n.subst ts) (k.subst ts) := by
  have tape : (fun i => ((![n,k] : Fin 2 → OTerm α) i).subst ts) =
      ![n.subst ts,k.subst ts] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · obtain rfl := Fin.eq_zero j
      rfl
  unfold memberGraph
  rw [programSubst,tape,sucSubst,zSubst]

private theorem belowSubst {α β : Type} (n k : OTerm α) (ts : α → OTerm β) :
    (memberBelow n k).subst (fun a => emb (ts a)) = memberBelow (n.subst ts) (k.subst ts) := by
  simp only [memberBelow,impSubst,graphSubst,orderSubst]

private abbrev invariant {α : Type} (k : OTerm α) : Formula (α ⊕ Fin 1) :=
  memberBelow (.var (.inr 0)) (k.relabel Sum.inl)

private theorem invariantCode {α : Type} (k n : OTerm α) :
    atCode (invariant k) n = memberBelow n k := by
  rw [atCode,instantiate,bindEmbedding]
  change (memberBelow (.var (.inr 0)) (k.relabel Sum.inl)).subst _ = _
  rw [belowSubst]
  simp only [liftBind,varBind]

private theorem invariantIndex {α : Type} (k : OTerm α) (i : Fin 3) :
    atIndex (invariant k) i = memberBelow (.var (.inr i)) (k.relabel Sum.inl) := by
  unfold atIndex
  change (memberBelow (.var (.inr 0)) (k.relabel Sum.inl)).relabel _ = _
  rw [belowRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

private theorem consBound {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (n h t k : OTerm α) (cell : D B Γ (consGraph n h t))
    (previous : D B Γ (memberBelow t k)) : D B Γ (memberBelow n k) := by
  let M := memberGraph n k
  obtain ⟨both⟩ := exact_OpenDenseConsBounds B α Γ n h t cell
  have headBound : D B Γ (ltF h n) := ⟨Derivation.conjunctionLeft both⟩
  have tailBound : D B Γ (ltF t n) := ⟨Derivation.conjunctionRight both⟩
  have useHead : D B (M :: Γ) ((eqn h k).imp (ltF k n)) := by
    obtain ⟨lower⟩ := addOne (eqn h k) (addOne M headBound)
    have same : Derivation B (eqn h k :: M :: Γ) (eqn h k) := Derivation.hypothesis List.mem_cons_self
    exact ⟨Derivation.implicationIntroduction (orderLeft n same lower)⟩
  have useTail : D B (M :: Γ) ((memberGraph t k).imp (ltF k n)) := by
    obtain ⟨prior⟩ := addOne (memberGraph t k) (addOne M previous)
    have inner : D B (memberGraph t k :: M :: Γ) (ltF k t) :=
      ⟨Derivation.implicationElimination prior (Derivation.hypothesis List.mem_cons_self)⟩
    obtain ⟨out⟩ := strictTrans k t n inner (addOne (memberGraph t k) (addOne M tailBound))
    exact ⟨Derivation.implicationIntroduction out⟩
  obtain ⟨out⟩ := (exact_OpenScratchMemberCases B α (M :: Γ)).2 n h t k (ltF k n)
    (addOne M cell) ⟨Derivation.hypothesis List.mem_cons_self⟩ useHead useTail
  exact ⟨Derivation.implicationIntroduction out⟩

private theorem constructorsAt (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (k : OTerm α) : D B Γ (constructors (invariant k)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (invariant k))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph n h t
  let R := memberBelow t (k.relabel j)
  let Δ := R :: C :: Γ.map (fun p => p.relabel j)
  change D B (Γ.map (fun p => p.relabel j))
    (C.imp ((atIndex (invariant k) 2).imp (atIndex (invariant k) 0)))
  simp only [invariantIndex]
  obtain ⟨out⟩ := consBound (B := B) (Γ := Δ) n h t (k.relabel j)
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction out)⟩

theorem exact_OpenScratchMemberBound : OpenScratchMemberBound := by
  intro B α Γ code key member
  have base : D B Γ (atCode (invariant key) z) := by
    rw [invariantCode]
    let M := memberGraph z key
    obtain ⟨no⟩ := (exact_OpenScratchMemberCases B α (M :: Γ)).1 z key
      ⟨refl z⟩ ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact ⟨Derivation.implicationIntroduction (Derivation.explosion no)⟩
  obtain ⟨base⟩ := base
  obtain ⟨step⟩ := constructorsAt B α Γ key
  have original : D B Γ (premises (invariant key)) := ⟨Derivation.conjunctionIntroduction base step⟩
  have current := actualOriginalListInductionAtCode B α Γ (invariant key) code original
  rw [invariantCode] at current
  obtain ⟨current⟩ := current
  obtain ⟨member⟩ := member
  exact ⟨Derivation.implicationElimination current member⟩
#print axioms exact_OpenScratchMemberBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsProofV1
