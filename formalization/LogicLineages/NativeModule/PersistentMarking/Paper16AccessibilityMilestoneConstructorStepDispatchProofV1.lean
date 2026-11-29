module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1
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

/-! Proof of `RawDispatchOnTypedLoop` (Fable G, 28 November 2026). Composition of checked openers:
`exact_ExtErase` (this lane) → `exact_OpenTypedStrictDualRawReports` (own-witness run) →
`exact_OpenTypedConstructorOwnCases` (root call / contextual frame) → `exact_ConstructorRootCases`
(payload tag below 6 with its guard / bottom-shaped target) → `exact_RawRootAtFromReports`;
the contextual frame is a non-root witness by `exact_OpenContextualWitnessNotRoot`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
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
open Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1 (moved threeInputsRename)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL)

attribute [local irreducible] programGraph

theorem exact_RawDispatchOnTypedLoop : RawDispatchOnTypedLoop := by
  intro S K W A c P Q C₀ W₀ Qr C s Vb U leaves Ann rawBase base rawT V T rawEq headCell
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
  apply headCell α Γ ctx ty q src goal facts.carried facts.head reports.before
  intro h which cell
  apply exact_OpenTypedConstructorOwnCases (atomicRoot (root (leafAtAuxiliary leaf))) Ann h which
    B α Γ q w r goal cell own
  · intro β j Δ keep rootOk call
    have cell' : D A.presentation c Δ (programGraph cellHead (numeral h) ![q.relabel j]) :=
      moved cell j Δ keep (by rw [programRename, numeralRename, inputsRename])
    apply exact_ConstructorRootCases Vb U leaves h which B β Δ (q.relabel j) (w.relabel j)
      (r.relabel j) (goal.relabel j) cell' call
    · intro tag arity listed small γ k Ω payload stay slot shape _
      let m := k ∘ j
      have twice (t : OTerm α) : (t.relabel j).relabel k = t.relabel m :=
        FirstOrder.Language.Term.relabel_relabel j k t
      have keep2 (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ω := by
        simpa only [m, formulaRelabelComposition] using stay _ (keep f hf)
      have close (fin : D A.presentation c Ω (goal.relabel m)) :
          D A.presentation c Ω ((goal.relabel j).relabel k) := by
        simpa only [m, formulaRelabelComposition] using fin
      have rootOk2 : D A.presentation c Ω
          (programGraph rootTest (suc z) ![q.relabel m,w.relabel m,r.relabel m]) :=
        moved rootOk k Ω stay
          (by rw [programRename, sucRelabel, zRelabel, threeInputsRename, twice q, twice w, twice r])
      rw [twice q, twice w, twice r] at slot
      rw [twice q, twice r] at shape
      have mk (t a : Nat)
          (sh : D A.presentation c Ω (programGraph (guard t a) (suc z) ![q.relabel m,payload,r.relabel m])) :=
        exact_RawRootAtFromReports t a B γ Ω (ctx.relabel m) (ty.relabel m) (q.relabel m)
          (w.relabel m) (r.relabel m) payload rootOk2 slot sh
      simp only [shapes, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at listed
      rcases listed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact close (five γ m Ω keep2 (Or.inl (Or.inl (mk 0 1 shape))))
      · exact close (five γ m Ω keep2 (Or.inl (Or.inr (Or.inl (mk 1 0 shape)))))
      · exact close (five γ m Ω keep2 (Or.inl (Or.inr (Or.inr (Or.inl (mk 2 3 shape))))))
      · exact close (five γ m Ω keep2 (Or.inl (Or.inr (Or.inr (Or.inr (mk 3 0 shape))))))
      · exact close (five γ m Ω keep2 (Or.inr (Exists.intro payload ⟨rootOk2, slot, shape⟩)))
      · exact close (abstraction γ m Ω keep2 (mk 5 0 shape))
      · exact absurd small (by decide)
      · exact absurd small (by decide)
    · intro γ k Ω stay shaped
      let m := k ∘ j
      have twice (t : OTerm α) : (t.relabel j).relabel k = t.relabel m :=
        FirstOrder.Language.Term.relabel_relabel j k t
      have keep2 (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ω := by
        simpa only [m, formulaRelabelComposition] using stay _ (keep f hf)
      have rootOk2 : D A.presentation c Ω
          (programGraph rootTest (suc z) ![q.relabel m,w.relabel m,r.relabel m]) :=
        moved rootOk k Ω stay
          (by rw [programRename, sucRelabel, zRelabel, threeInputsRename, twice q, twice w, twice r])
      rw [twice r] at shaped
      have fin := bottom γ m Ω keep2 rootOk2 shaped
      simpa only [m, formulaRelabelComposition] using fin
  · intro tag kind arity slot kept β j Δ a k b frameKind keep witness _ _ _ _ _
    have distinct : tag ≠ 0 := by
      unfold ConstructorFrameKind at frameKind
      rcases frameKind with e | e | e <;> (cases e; decide)
    exact contextual β j Δ keep
      (exact_OpenContextualWitnessNotRoot tag distinct B β Δ (q.relabel j) (w.relabel j)
        (r.relabel j) witness)

#print axioms exact_RawDispatchOnTypedLoop

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchProofV1
