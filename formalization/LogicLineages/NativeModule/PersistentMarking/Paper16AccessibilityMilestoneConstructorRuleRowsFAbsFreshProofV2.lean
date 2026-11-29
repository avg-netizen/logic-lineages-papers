module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (equalEqn)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn emb bindEmbedding varBind)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy decodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalProbeTargets (typedAt typeCode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (typedSubst typedRename computableSubst)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem transportTyped (H : Program 2) (σ : LogicLineages.OrdinalComparison.Source.Ty)
    (x y : OTerm α) (same : Nonempty (Derivation B Γ (eqn x y)))
    (typed : Nonempty (Derivation B Γ (typedAt H σ x))) :
    Nonempty (Derivation B Γ (typedAt H σ y)) := by
  let row := typedAt H σ (.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))
  have value (v : OTerm α) : instantiate row (emb v) = typedAt H σ v := by
    simp only [instantiate,row,bindEmbedding,typedSubst,varBind]
  obtain ⟨same⟩ := same
  obtain ⟨typed⟩ := typed
  have old : Derivation B Γ (instantiate row (emb x)) := by rw [value]; exact typed
  have moved := Derivation.equalityElimination row (emb x) (emb y) same old
  rw [value] at moved
  exact ⟨moved⟩

private theorem transportComputable (p : Program 3) (σ : LogicLineages.OrdinalComparison.Source.Ty)
    (x y : OTerm α) (same : Nonempty (Derivation B Γ (eqn x y)))
    (typed : Nonempty (Derivation B Γ (formula p σ x))) :
    Nonempty (Derivation B Γ (formula p σ y)) := by
  let row := formula p σ (.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))
  have value (v : OTerm α) : instantiate row (emb v) = formula p σ v := by
    simp only [instantiate,row,bindEmbedding,computableSubst,varBind]
  obtain ⟨same⟩ := same
  obtain ⟨typed⟩ := typed
  have old : Derivation B Γ (instantiate row (emb x)) := by rw [value]; exact typed
  have moved := Derivation.equalityElimination row (emb x) (emb y) same old
  rw [value] at moved
  exact ⟨moved⟩

private theorem compiledType (τ : Ty) : typeCode (formulaType τ) = encodeTy τ := by
  induction τ with
  | ground => rfl
  | arrow σ τ hσ hτ =>
    simp [typeCode,formulaType,encodeTy,hσ,hτ,NumberedWindowActualPairAlgorithmChecks.currentPair]

private theorem sameCode {σ τ : Ty} (eq : typeCode (formulaType σ) = typeCode (formulaType τ)) : σ = τ := by
  have en := (compiledType σ).symm.trans (eq.trans (compiledType τ))
  apply Option.some.inj
  simpa only [roundtrip] using congrArg decodeTy en

private theorem twoTypes (A : InstalledWindow S K W) (c : Nat) (σ τ : Ty) (a : OTerm α)
    (differ : σ ≠ τ) (s : D A.presentation c Γ (typedOn A σ a))
    (t : D A.presentation c Γ (typedOn A τ a)) :
    D A.presentation c Γ (⊥ : Formula α) := by
  let B := sourceBody A.presentation c
  apply programCases rawResult ![a] (⊥ : Formula α)
  intro β j Δ result keep report
  rw [inputsRename] at report
  have left : D A.presentation c Δ (typedOn A σ (a.relabel j)) := by
    simpa only [typedOn,typedRename] using renameInto s j Δ keep
  have right : D A.presentation c Δ (typedOn A τ (a.relabel j)) := by
    simpa only [typedOn,typedRename] using renameInto t j Δ keep
  have sCode := openResult A.probes W (formulaType σ) B β Δ (a.relabel j) result left report
  have tCode := openResult A.probes W (formulaType τ) B β Δ (a.relabel j) result right report
  rw [equalEqn] at sCode tCode
  obtain ⟨sValue⟩ := sCode
  obtain ⟨tValue⟩ := tCode
  exact ⟨numeralNeApply _ _ (fun eq => differ (sameCode eq)) (trans (symm sValue) tValue)⟩

theorem exact_FAbsFreshComputable : FAbsFreshComputable := by
  intro S K W A c σ τ α Γ u a source target equal given
  by_cases same : σ = τ
  · subst σ
    exact transportComputable (windowApp A) (formulaType τ) u a equal given
  · have moved := transportTyped (chosenH A.probes W) (formulaType σ) u a equal source
    obtain ⟨bad⟩ := twoTypes A c σ τ a same moved target
    exact ⟨Derivation.explosion bad⟩

#print axioms exact_FAbsFreshComputable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshProofV2
