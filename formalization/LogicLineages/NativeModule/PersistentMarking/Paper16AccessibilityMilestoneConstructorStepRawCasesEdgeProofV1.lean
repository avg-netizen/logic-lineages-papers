module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Proof of `TypedDirectEdgeOpen` (Fable G, 28 November 2026). Target sha256 is recorded in
`verification/local-fable-continuation-2026-11-28/fableG/LEDGER.md`.

The physical opener `exact_OpenPhysicalUnderlyingReports` gives both address reports on one tape
`ctx, ty`, both guards, the target carrier and the raw/least calls. The address equations are
`rebuildAddress` at reflexive coordinates. The type code of the tape is read from the source typing
(`openResult`); the target is typed at some listed type (`CarrierTypingCases`), whose code is the
same tape type, so it is the source type (the argument of `exact_OpenPositiveTypeClash`, here on a
direct edge). -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesEdgeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (equalEqn)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy decodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof (exact_OpenPhysicalUnderlyingReports)
open NumberedWindowInternalNeutralFactsTargets (D direct)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1 (transportCarrier transportTyped)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn carrierOn)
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

theorem exact_TypedDirectEdgeOpen : TypedDirectEdgeOpen := by
  intro S K W A c typing τ α Γ x y goal typed step use
  let B := sourceBody A.presentation c
  refine exact_OpenPhysicalUnderlyingReports A.scalar A.contextGuard A.typeGuard A.raw A.least
    c x y goal step ?_
  intro β j Δ ctx ty src dst cert q w r keep source target pc pt carried calls
  obtain ⟨row⟩ := calls
  let reports := Derivation.conjunctionRight row
  let queries := Derivation.conjunctionRight reports
  have rawAcc : D A.presentation c Δ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) :=
    ⟨Derivation.conjunctionLeft reports⟩
  have leastQ : D A.presentation c Δ (programGraph A.least (suc src) ![ctx,ty,q]) :=
    ⟨Derivation.conjunctionLeft queries⟩
  have leastR : D A.presentation c Δ (programGraph A.least (suc dst) ![ctx,ty,r]) :=
    ⟨Derivation.conjunctionRight queries⟩
  have ex : D A.presentation c Δ (eqn (x.relabel j) (addressTerm ctx ty src)) :=
    rebuildAddress (x.relabel j) ctx ty src ctx ty src source ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl src⟩
  have ey : D A.presentation c Δ (eqn (y.relabel j) (addressTerm ctx ty dst)) :=
    rebuildAddress (y.relabel j) ctx ty dst ctx ty dst target ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl dst⟩
  have typed' : D A.presentation c Δ (typedOn A τ (x.relabel j)) := by
    simpa only [typedOn,typedRename] using renameInto typed j Δ keep
  have codeX := openResult A.probes W (formulaType τ) B β Δ (x.relabel j) ty typed'
    (resultReport _ ctx ty src source)
  rw [equalEqn] at codeX
  have contextOk : D A.presentation c Δ (programGraph A.contextGuard (suc z) ![ctx]) := pc
  have typeOk : D A.presentation c Δ (programGraph A.typeGuard (suc z) ![ty]) := pt
  have carried' : D A.presentation c Δ (carrierOn A c (y.relabel j)) := carried
  apply typing β Δ (y.relabel j) (goal.relabel j) carried'
  intro ρ listed
  have guess : D A.presentation c (typedOn A ρ (y.relabel j) :: Δ) (typedOn A ρ (y.relabel j)) := hyp
  have codeY := openResult A.probes W (formulaType ρ) B β _ (y.relabel j) ty guess
    (resultReport _ ctx ty dst (wk target))
  rw [equalEqn] at codeY
  by_cases equal : ρ = τ
  · subst ρ
    have tc : D A.presentation c Δ (eqn ty (numeral (encodeTy τ))) := by
      rw [← compiledType τ]
      exact codeX
    refine use β j _ ctx ty q w r src dst (fun f hf => List.mem_cons_of_mem _ (keep f hf))
      (wk ex) (wk ey) ?_
    exact ⟨wk tc, wk contextOk, wk typeOk, wk rawAcc, wk leastQ, wk leastR,
      transportCarrier _ _ _ _ (wk ey) (wk carried'), transportTyped _ _ _ _ (wk ey) guess⟩
  · obtain ⟨e₀⟩ := codeY
    obtain ⟨e₁⟩ := wk (g := typedOn A ρ (y.relabel j)) codeX
    exact ⟨Derivation.explosion
      (numeralNeApply _ _ (fun same => equal (codeInjective same)) (trans (symm e₀) e₁))⟩

#print axioms exact_TypedDirectEdgeOpen

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesEdgeProofV1
