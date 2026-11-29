module

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! Rule exhaustion at the actual wrapped typed loop. The installed least
and constructor recognizer supply the raw source header using context-stable
cases. All four original RawDispatch callbacks retain their exact contexts. -/


public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root shapes guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
  (exact_OpenTypedConstructorOwnCases exact_OpenTypedStrictDualRawReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesProofV1
  (exact_OpenContextualWitnessNotRoot)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsRootProofV1 (exact_ConstructorRootCases)
open Paper16AccessibilityMilestoneCommonTupleConstructorRootProofV1 (exact_HeaderSourceHeadCellCases)
open Paper16AccessibilityMilestoneCommonTupleConstructorDispatchTargetsV1
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1 (moved threeInputsRename)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL)

attribute [local irreducible] programGraph

theorem exact_HeaderRawDispatchOnTypedLoop : HeaderRawDispatchOnTypedLoop := by
  intro S K W A c P Q C₀ W₀ Qr C s Vb U leaves Ann rawBase base rawT V T L₁ rawEq headEq leastEq
    τ hτ α Γ ctx ty q w r src dst goal reports facts five abstraction bottom contextual
  let B := sourceBody A.presentation c
  let leaf := withBetaLeaf Vb U (headFrontLeaf leaves)
  have accepted := reports.raw
  rw [rawEq] at accepted
  have old := exact_ExtErase S K C₀ A.contextGuard A.typeGuard A.scalar W₀ A.least
    (chosenH A.probes W) Qr (typedStrictDualRaw C s leaf Ann rawBase base rawT V T)
    B α Γ ctx ty q w r accepted
  have opened := exact_OpenTypedStrictDualRawReports C s leaf Ann rawBase base rawT V T
    B α Γ ctx ty q w r old
  have own := andL (andL opened)
  have headCases := exact_HeaderSourceHeadCellCases S K W A c P L₁ headEq leastEq
  apply headCases α Γ ctx ty q src goal facts.carried facts.head reports.before
  intro β j Δ h keep which cell
  let ctxj := ctx.relabel j
  let tyj := ty.relabel j
  let qj := q.relabel j
  let wj := w.relabel j
  let rj := r.relabel j
  let goalj := goal.relabel j
  have ownj := renameInto own j Δ keep
  simp only [programRename,threeInputsRename,sucRelabel,zRelabel] at ownj
  have retain (γ : Type) (k : β → γ) (Ω : List (Formula γ))
      (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
    intro f hf
    simpa only [formulaRelabelComposition] using stay _ (keep f hf)
  have fiveLocal (γ : Type) (k : β → γ) (Ω : List (Formula γ))
      (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω)
      (family : FiveRootReport A c Ω (ctxj.relabel k) (tyj.relabel k) (qj.relabel k)
        (wj.relabel k) (rj.relabel k)) : D A.presentation c Ω (goalj.relabel k) := by
    have family' : FiveRootReport A c Ω (ctx.relabel (k ∘ j)) (ty.relabel (k ∘ j))
        (q.relabel (k ∘ j)) (w.relabel (k ∘ j)) (r.relabel (k ∘ j)) := by
      simpa only [ctxj,tyj,qj,wj,rj,FirstOrder.Language.Term.relabel_relabel] using family
    simpa only [goalj,formulaRelabelComposition] using five γ (k ∘ j) Ω (retain γ k Ω stay) family'
  have abstractionLocal (γ : Type) (k : β → γ) (Ω : List (Formula γ))
      (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω)
      (family : D A.presentation c Ω (programGraph
        (Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2.rawRootAt 5 0)
        (suc z) ![ctxj.relabel k,tyj.relabel k,qj.relabel k,wj.relabel k,rj.relabel k])) :
      D A.presentation c Ω (goalj.relabel k) := by
    simp only [ctxj,tyj,qj,wj,rj,FirstOrder.Language.Term.relabel_relabel] at family
    simpa only [goalj,formulaRelabelComposition] using
      abstraction γ (k ∘ j) Ω (retain γ k Ω stay) family
  have bottomLocal (γ : Type) (k : β → γ) (Ω : List (Formula γ))
      (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω)
      (root : D A.presentation c Ω (programGraph rootTest (suc z)
        ![qj.relabel k,wj.relabel k,rj.relabel k]))
      (shaped : D A.presentation c Ω (programGraph
        (NumberedWindowInternalSparsePathEnvelope.nodeGood
          (NumberedWindowInternalFreshProbeDispatchProgram.literal 1 3) 1)
        (suc z) ![rj.relabel k])) : D A.presentation c Ω (goalj.relabel k) := by
    simp only [qj,wj,rj,FirstOrder.Language.Term.relabel_relabel] at root shaped
    simpa only [goalj,formulaRelabelComposition] using
      bottom γ (k ∘ j) Ω (retain γ k Ω stay) root shaped
  have contextualLocal (γ : Type) (k : β → γ) (Ω : List (Formula γ))
      (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω)
      (no : D A.presentation c Ω (programGraph rootTest z
        ![qj.relabel k,wj.relabel k,rj.relabel k])) : D A.presentation c Ω (goalj.relabel k) := by
    simp only [qj,wj,rj,FirstOrder.Language.Term.relabel_relabel] at no
    simpa only [goalj,formulaRelabelComposition] using
      contextual γ (k ∘ j) Ω (retain γ k Ω stay) no
  apply exact_OpenTypedConstructorOwnCases (atomicRoot (root (leafAtAuxiliary leaf))) Ann h which
    B β Δ qj wj rj goalj cell ownj
  · intro γ k Ω keep rootOk call
    have cell' : D A.presentation c Ω (programGraph cellHead (numeral h) ![qj.relabel k]) :=
      moved cell k Ω keep (by rw [programRename, numeralRename, inputsRename])
    apply exact_ConstructorRootCases Vb U leaves h which B γ Ω (qj.relabel k) (wj.relabel k)
      (rj.relabel k) (goalj.relabel k) cell' call
    · intro tag arity listed small δ l Ξ payload stay slot shape _
      let m := l ∘ k
      have twice (t : OTerm β) : (t.relabel k).relabel l = t.relabel m :=
        FirstOrder.Language.Term.relabel_relabel k l t
      have keep2 (f : Formula β) (hf : f ∈ Δ) : f.relabel m ∈ Ξ := by
        simpa only [m, formulaRelabelComposition] using stay _ (keep f hf)
      have close (fin : D A.presentation c Ξ (goalj.relabel m)) :
          D A.presentation c Ξ ((goalj.relabel k).relabel l) := by
        simpa only [m, formulaRelabelComposition] using fin
      have rootOk2 : D A.presentation c Ξ
          (programGraph rootTest (suc z) ![qj.relabel m,wj.relabel m,rj.relabel m]) :=
        moved rootOk l Ξ stay
          (by rw [programRename, sucRelabel, zRelabel, threeInputsRename, twice qj, twice wj, twice rj])
      rw [twice qj, twice wj, twice rj] at slot
      rw [twice qj, twice rj] at shape
      have mk (t a : Nat)
          (sh : D A.presentation c Ξ (programGraph (guard t a) (suc z) ![qj.relabel m,payload,rj.relabel m])) :=
        exact_RawRootAtFromReports t a B δ Ξ (ctxj.relabel m) (tyj.relabel m) (qj.relabel m)
          (wj.relabel m) (rj.relabel m) payload rootOk2 slot sh
      simp only [shapes, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at listed
      rcases listed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact close (fiveLocal δ m Ξ keep2 (Or.inl (Or.inl (mk 0 1 shape))))
      · exact close (fiveLocal δ m Ξ keep2 (Or.inl (Or.inr (Or.inl (mk 1 0 shape)))))
      · exact close (fiveLocal δ m Ξ keep2 (Or.inl (Or.inr (Or.inr (Or.inl (mk 2 3 shape))))))
      · exact close (fiveLocal δ m Ξ keep2 (Or.inl (Or.inr (Or.inr (Or.inr (mk 3 0 shape))))))
      · exact close (fiveLocal δ m Ξ keep2 (Or.inr (Exists.intro payload ⟨rootOk2, slot, shape⟩)))
      · exact close (abstractionLocal δ m Ξ keep2 (mk 5 0 shape))
      · exact absurd small (by decide)
      · exact absurd small (by decide)
    · intro δ l Ξ stay shaped
      let m := l ∘ k
      have twice (t : OTerm β) : (t.relabel k).relabel l = t.relabel m :=
        FirstOrder.Language.Term.relabel_relabel k l t
      have keep2 (f : Formula β) (hf : f ∈ Δ) : f.relabel m ∈ Ξ := by
        simpa only [m, formulaRelabelComposition] using stay _ (keep f hf)
      have rootOk2 : D A.presentation c Ξ
          (programGraph rootTest (suc z) ![qj.relabel m,wj.relabel m,rj.relabel m]) :=
        moved rootOk l Ξ stay
          (by rw [programRename, sucRelabel, zRelabel, threeInputsRename, twice qj, twice wj, twice rj])
      rw [twice rj] at shaped
      have fin := bottomLocal δ m Ξ keep2 rootOk2 shaped
      simpa only [m, formulaRelabelComposition] using fin
  · intro tag kind arity slot kept γ k Ω a l b frameKind keep witness _ _ _ _ _
    have distinct : tag ≠ 0 := by
      unfold ConstructorFrameKind at frameKind
      rcases frameKind with e | e | e <;> (cases e; decide)
    exact contextualLocal γ k Ω keep
      (exact_OpenContextualWitnessNotRoot tag distinct B γ Ω (qj.relabel k) (wj.relabel k)
        (rj.relabel k) witness)

#print axioms exact_HeaderRawDispatchOnTypedLoop

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorDispatchProofV1
