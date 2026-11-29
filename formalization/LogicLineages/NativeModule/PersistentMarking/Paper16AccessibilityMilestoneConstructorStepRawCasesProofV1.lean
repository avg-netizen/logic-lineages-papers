module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesEdgeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFiveRootsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! Proofs of `ConstructorReductCasesFromRawCases`, `FiveRootsCaseOnInstalledRaw` and
`ConstructorStepOnInstalledRaw` (Fable G, 28 November 2026). Pure assembly:

* the typed direct edge is opened by `exact_TypedDirectEdgeOpen`; the source hypotheses move to the
  literal address by `transportFacts`;
* each branch of the (premised) dispatch renames the reports, calls its case, and moves the
  conclusion back along the target equation;
* the five root cases are `exact_FiveConstructorRootReducts`;
* the step follows by `exact_ConstructorStepFromReducts` (the neutral lemma).

`constructorStepIsField` records that the conclusion is the body of the `OpenRows` field. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsFiveRootsProofV1 (exact_FiveConstructorRootReducts)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1 (exact_ConstructorStepFromReducts)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1 (ConstructorStep)
open Paper16AccessibilityMilestoneConstructorStepRawCasesEdgeProofV1 (exact_TypedDirectEdgeOpen)
open Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
open Paper16AccessibilityMilestoneOpenRowsTargetsV2 (OpenRows)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk mp computableRename atomRename')
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

attribute [local irreducible] programGraph

section Calculus

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem disjRename {β : Type} (p q : Formula α) (j : α → β) :
    (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j := rfl

private theorem orRight {p q : Formula α} (h : Nonempty (Derivation body Γ q)) :
    Nonempty (Derivation body Γ (p ⊔ q)) := by
  obtain ⟨d⟩ := wk (g := p.not) h
  exact ⟨Derivation.implicationIntroduction d⟩

private theorem orLeft {p q : Formula α} (h : Nonempty (Derivation body Γ p)) :
    Nonempty (Derivation body Γ (p ⊔ q)) := by
  have no : Nonempty (Derivation body (p.not :: Γ) (p.imp ⊥)) := hyp
  obtain ⟨bad⟩ := mp no (wk h)
  exact ⟨Derivation.implicationIntroduction (Derivation.explosion bad)⟩

end Calculus

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- What every branch of the dispatch needs after its renaming. -/
private theorem branchData {A : InstalledWindow S K W} {c : Nat} {P : StackPrograms}
    {Q : ConstructorPrograms} {τ : Ty} {β γ : Type} {Δ : List (Formula β)}
    {ctx ty q w r src dst y' : OTerm β}
    (reports : EdgeReports A c τ Δ ctx ty q w r src dst)
    (facts : SourceFacts A c P Q τ Δ (addressTerm ctx ty src))
    (ey : D A.presentation c Δ (eqn y' (addressTerm ctx ty dst)))
    (k : β → γ) (Ω : List (Formula γ)) (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    EdgeReports A c τ Ω (ctx.relabel k) (ty.relabel k) (q.relabel k) (w.relabel k)
        (r.relabel k) (src.relabel k) (dst.relabel k) ∧
      SourceFacts A c P Q τ Ω (addressTerm (ctx.relabel k) (ty.relabel k) (src.relabel k)) ∧
      D A.presentation c Ω
        (eqn (addressTerm (ctx.relabel k) (ty.relabel k) (dst.relabel k)) (y'.relabel k)) := by
  refine ⟨renameReports reports k Ω stay, ?_, ?_⟩
  · have shifted := renameFacts facts k Ω stay
    rw [renameAddress] at shifted
    exact shifted
  · exact symmetric (moved ey k Ω stay (by rw [eqnRelabel, renameAddress]))

theorem exact_ConstructorReductCasesFromRawCases : ConstructorReductCasesFromRawCases := by
  intro S K W A c P Q typing dispatch five abstraction bottom contextual τ hτ α Γ x y
    held typed head args smaller step
  apply exact_TypedDirectEdgeOpen S K W A c typing τ α Γ x y _ typed step
  intro β j Δ ctx ty q w r src dst keep ex ey reports
  have start : SourceFacts A c P Q τ Γ x := ⟨held, typed, head, args, smaller⟩
  have facts : SourceFacts A c P Q τ Δ (addressTerm ctx ty src) :=
    transportFacts (renameFacts start j Δ keep) ex
  rw [disjRename, atomRename', computableRename]
  apply dispatch τ hτ β Δ ctx ty q w r src dst _ reports facts
  · intro γ k Ω stay report
    obtain ⟨reports', facts', back⟩ := branchData reports facts ey k Ω stay
    have done := five τ hτ γ Ω _ _ _ _ _ _ _ reports' facts' report
    rw [disjRename, atomRename', computableRename]
    exact orRight (transportComputable _ _ _ _ back done)
  · intro γ k Ω stay report
    obtain ⟨reports', facts', back⟩ := branchData reports facts ey k Ω stay
    have done := abstraction τ hτ γ Ω _ _ _ _ _ _ _ reports' facts' report
    rw [disjRename, atomRename', computableRename]
    exact orRight (transportComputable _ _ _ _ back done)
  · intro γ k Ω stay root shaped
    obtain ⟨reports', facts', back⟩ := branchData reports facts ey k Ω stay
    have done := bottom τ hτ γ Ω _ _ _ _ _ _ _ reports' facts' root shaped
    rw [disjRename, atomRename', computableRename]
    exact orLeft (transportAtom _ _ _ back done)
  · intro γ k Ω stay report
    obtain ⟨reports', facts', back⟩ := branchData reports facts ey k Ω stay
    have done := contextual τ hτ γ Ω _ _ _ _ _ _ _ reports' facts' report
    rw [disjRename, atomRename', computableRename]
    exact orRight (transportComputable _ _ _ _ back done)

theorem exact_FiveRootsCaseOnInstalledRaw : FiveRootsCaseOnInstalledRaw := by
  intro S K W A c P Q C W₀ oldRaw extrasFuel closed typing downward eqs
    τ hτ α Γ ctx ty q w r src dst reports facts family
  exact exact_FiveConstructorRootReducts S K W A c P Q C W₀ oldRaw extrasFuel τ closed hτ typing
    downward eqs.head eqs.argument eqs.base eqs.extras eqs.below eqs.raw
    α Γ ctx ty q w r src dst reports.typeCode reports.contextValid reports.typeValid reports.raw
    reports.before reports.after reports.targetCarrier reports.targetType
    facts.arguments facts.smaller family

theorem exact_ConstructorStepOnInstalledRaw : ConstructorStepOnInstalledRaw := by
  intro S K W A L₀ U c win P Q C W₀ oldRaw extrasFuel joined shape closed typing downward eqs
    dispatch abstraction bottom contextual
  exact exact_ConstructorStepFromReducts S K W A L₀ U c win P Q joined shape eqs.head
    (exact_ConstructorReductCasesFromRawCases S K W A c P Q typing dispatch
      (exact_FiveRootsCaseOnInstalledRaw S K W A c P Q C W₀ oldRaw extrasFuel closed typing
        downward eqs)
      abstraction bottom contextual)

/-- The conclusion of the assembly is the body of the field `constructorStep` of `OpenRows`. -/
theorem constructorStepIsField (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms) (N : Nat) (bt : Program 3)
    (rows : OpenRows A L₀ U c P Q N bt) : ConstructorStep A c P Q :=
  rows.constructorStep

#print axioms exact_ConstructorReductCasesFromRawCases
#print axioms exact_FiveRootsCaseOnInstalledRaw
#print axioms exact_ConstructorStepOnInstalledRaw
#print axioms constructorStepIsField

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesProofV1
