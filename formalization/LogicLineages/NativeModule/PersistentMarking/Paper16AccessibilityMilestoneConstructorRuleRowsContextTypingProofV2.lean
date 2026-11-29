module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenForwardProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityDownwardProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalComputabilityDownwardProof (edgeCases)
open ID1Completion.InternalControlGraphSupportProof (equalEqn)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowArithmeticTyCode (encodeTy decodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (reportsCases)
open NumberedWindowInternalSparseAddressPositiveOpenForwardProof (forward)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR wk hyp typedRename)

attribute [local irreducible] programGraph

private theorem compiledType (τ : Ty) : typeCode (formulaType τ) = encodeTy τ := by
  induction τ with
  | ground => rfl
  | arrow σ τ hσ hτ =>
    simp [typeCode,formulaType,encodeTy,hσ,hτ,NumberedWindowActualPairAlgorithmChecks.currentPair]

private theorem codeInjective :
    Function.Injective (fun τ : Ty => typeCode (formulaType τ)) := by
  intro t u same
  have enc : encodeTy t = encodeTy u := (compiledType t).symm.trans (same.trans (compiledType u))
  apply Option.some.inj
  simpa only [roundtrip] using congrArg decodeTy enc

private theorem resultReport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (q ctx ty raw : OTerm α) (h : Nonempty (Derivation B Γ (addressReport q ctx ty raw))) :
    Nonempty (Derivation B Γ (unary rawResult ty q)) := by
  unfold addressReport at h
  exact andL (andR (andR h))

theorem exact_OpenPositiveTypeClash : OpenPositiveTypeClash := by
  intro S K W A c ρ τ unequal α Γ a b source target step
  let B := sourceBody A.presentation c
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  apply edgeCases A.presentation c a b (⊥ : Formula α) step
  intro β j Δ witness keep cert
  let src := a.relabel j
  let dst := b.relabel j
  have accepted := (exact_CertificateRules A.scalar (jRaw A.scalar) A.path
    (dCore A.scalar A.path permutation) false c B β Δ src dst witness).1 cert
  have physical : Nonempty (Derivation B Δ (programGraph A.path (suc z) ![src,witness,dst])) := by
    unfold accepts at accepted
    unfold programGraph
    exact accepted
  have known := forward A.contextGuard A.typeGuard R A.least src witness dst physical
  have old : D A.presentation c Δ (typedOn A ρ src) := by
    simpa only [typedOn,typedRename] using renameInto source j Δ keep
  have new : D A.presentation c Δ (typedOn A τ dst) := by
    simpa only [typedOn,typedRename] using renameInto target j Δ keep
  change Nonempty (Derivation B Δ (⊥ : Formula β))
  apply reportsCases A.contextGuard A.typeGuard R A.least src witness dst (⊥ : Formula β) known
  intro γ k Θ ctx ty p q retain result
  have left : D A.presentation c Θ (typedOn A ρ (src.relabel k)) := by
    simpa only [typedOn,typedRename] using renameInto old k Θ retain
  have right : D A.presentation c Θ (typedOn A τ (dst.relabel k)) := by
    simpa only [typedOn,typedRename] using renameInto new k Θ retain
  have t₀ := openResult A.probes W (formulaType ρ) B γ Θ (src.relabel k) ty left
    (resultReport _ ctx ty p (andL result))
  have t₁ := openResult A.probes W (formulaType τ) B γ Θ (dst.relabel k) ty right
    (resultReport _ ctx ty q (andL (andR result)))
  rw [equalEqn] at t₀ t₁
  obtain ⟨e₀⟩ := t₀
  obtain ⟨e₁⟩ := t₁
  exact ⟨numeralNeApply _ _ (fun same => unequal (codeInjective same)) (trans (symm e₀) e₁)⟩

theorem exact_OpenPositiveTypedBack : OpenPositiveTypedBack := by
  intro S K W A c cases τ α Γ a b domain typed step
  apply cases α Γ a (typedOn A τ a) domain
  intro ρ listed
  have guess : D A.presentation c (typedOn A ρ a :: Γ) (typedOn A ρ a) := hyp
  by_cases equal : ρ = τ
  · subst ρ
    exact guess
  · obtain ⟨bad⟩ := exact_OpenPositiveTypeClash S K W A c ρ τ equal α _
      a b guess (wk typed) (wk step)
    exact ⟨Derivation.explosion bad⟩

#print axioms exact_OpenPositiveTypeClash
#print axioms exact_OpenPositiveTypedBack

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingProofV2
