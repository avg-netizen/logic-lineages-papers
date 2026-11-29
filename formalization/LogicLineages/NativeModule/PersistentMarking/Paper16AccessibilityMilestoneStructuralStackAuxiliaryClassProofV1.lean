module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxClassLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxClassReadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Exact physical auxiliary observations of a filtered least report.
Frozen target SHA-256 `16a5b499df69a67f65d6ef284f2e8caa759c131519d66a009553a32a9ccdee46`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl congSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (D exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastReport)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator childGuardedLeast)
open NumberedWindowInternalLiteralAuxProfileLeastProof (auxProfileLeast matchCoordinates)
open NumberedWindowInternalLiteralAuxProfileLeastOpenProof
  (exact_OpenLiteralAuxProfileShape exact_OpenLiteralAuxProfileFields exact_OpenLiteralAuxCoordinateEquality)
open NumberedWindowInternalLiteralAuxClassLeastProof (functionClass argumentClass compareChildClass)
open NumberedWindowInternalLiteralAuxClassLeastOpenProof (exact_OpenLiteralAuxClassLeastReport exact_OpenLiteralAuxClassTests)
open NumberedWindowInternalLiteralAuxClassReadProof
  (exact_OpenLiteralFunctionClass exact_OpenLiteralArgumentClass exact_OpenChildClassTransfer)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (termReports)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem compared (p : Program 2) (ctx seed target rebuilt : OTerm α)
    (same : D B Γ (eqn target rebuilt))
    (found : G B Γ (compareChildClass p) (suc z) ![ctx,seed,suc target]) :
    G B Γ (compareChildClass p) (suc z) ![ctx,seed,suc rebuilt] :=
  inputsTransport (compareChildClass p) (suc z) ![ctx,seed,suc target] ![ctx,seed,suc rebuilt]
    (fun i => Fin.cases (show D B Γ (eqn ctx ctx) from ⟨refl _⟩)
      (Fin.cases (show D B Γ (eqn seed seed) from ⟨refl _⟩)
        (Fin.cases (same.map congSuc) (fun j => Fin.elim0 j))) i) found

theorem exact_FilteredAuxiliaryLeastCases : FilteredAuxiliaryLeastCases := by
  intro L B α Γ ctx dom cod fn arg target goal selected use
  let seed := auxiliaryTerm dom cod fn arg
  let Lc := childGuardedLeast L
  let Lp := auxProfileLeast L
  obtain ⟨raw⟩ := exact_OpenAtomicLeastReport (headerLeast (fullAuxiliaryDecorator L)) ctx cod seed target selected
  obtain ⟨header⟩ := exact_OpenLiteralHeaderLeastReport (fullAuxiliaryDecorator L) ctx cod seed target
    ⟨Derivation.conjunctionLeft raw⟩
  have classRun : G B Γ (fullAuxiliaryDecorator L) (suc target) ![ctx,cod,seed] :=
    ⟨Derivation.conjunctionLeft header⟩
  obtain ⟨classes⟩ := exact_OpenLiteralAuxClassLeastReport Lc ctx cod seed target classRun
  obtain ⟨atAtom⟩ := exact_OpenAtomicLeastReport (headerLeast Lp) ctx cod seed target
    ⟨Derivation.conjunctionLeft classes⟩
  obtain ⟨atHeader⟩ := exact_OpenLiteralHeaderLeastReport Lp ctx cod seed target
    ⟨Derivation.conjunctionLeft atAtom⟩
  have profile : G B Γ Lp (suc target) ![ctx,cod,seed] := ⟨Derivation.conjunctionLeft atHeader⟩
  have inputShape := (termReports (body := B) (Γ := Γ) dom cod fn arg).1
  have outputShape := (exact_OpenLiteralAuxProfileShape L ctx cod seed target profile).1 inputShape
  obtain ⟨childComparisons⟩ := exact_OpenLiteralAuxClassTests Lc ctx cod seed target classRun inputShape
  obtain ⟨coordinateComparisons⟩ := exact_OpenLiteralAuxProfileFields L ctx cod seed target profile inputShape
  apply exact_OpenCoverHeaderFields 6 4 B α Γ target goal outputShape
  intro β j Δ values keep len reads packed
  rcases values with _ | ⟨d,_ | ⟨c,_ | ⟨f,_ | ⟨a,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
  let s := ctx.relabel j
  let dm := dom.relabel j
  let cd := cod.relabel j
  let fx := fn.relabel j
  let ax := arg.relabel j
  let source := auxiliaryTerm dm cd fx ax
  let original := target.relabel j
  let output := auxiliaryTerm d c f a
  have shape : D B Δ (eqn original output) := packed
  have firstClass : G B Γ (compareChildClass (functionClass Lc)) (suc z) ![ctx,seed,suc target] :=
    ⟨Derivation.conjunctionLeft childComparisons⟩
  have secondClass : G B Γ (compareChildClass (argumentClass Lc)) (suc z) ![ctx,seed,suc target] :=
    ⟨Derivation.conjunctionRight childComparisons⟩
  have first := renameInto firstClass j Δ keep
  have second := renameInto secondClass j Δ keep
  simp only [programRename,tripleInputsRename,seed,auxiliaryRename,sucRelabel,zRelabel] at first second
  have domField : G B Γ (matchCoordinates (field 0)) (suc z) ![seed,suc target] :=
    ⟨Derivation.conjunctionLeft coordinateComparisons⟩
  have codField : G B Γ (matchCoordinates (field 1)) (suc z) ![seed,suc target] :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight coordinateComparisons)⟩
  have domain := renameInto domField j Δ keep
  have codomain := renameInto codField j Δ keep
  simp only [programRename,binaryInputsRename,seed,auxiliaryRename,sucRelabel,zRelabel] at domain codomain
  obtain ⟨_,sourceReads⟩ := termReports (body := B) (Γ := Δ) dm cd fx ax
  have dEq := exact_OpenLiteralAuxCoordinateEquality (field 0) source original dm d
    sourceReads.1 reads.1 domain
  have cEq := exact_OpenLiteralAuxCoordinateEquality (field 1) source original cd c
    sourceReads.2.1 reads.2.1 codomain
  have fCmp := compared (functionClass Lc) s source original output shape first
  have aCmp := compared (argumentClass Lc) s source original output shape second
  refine use β j Δ d c f a keep shape dEq cEq ?_ ?_
  · intro val
    have f₀ := exact_OpenLiteralFunctionClass (B := B) (Γ := Δ) Lc s dm cd fx ax val
    have f₁ := exact_OpenLiteralFunctionClass (B := B) (Γ := Δ) Lc s d c f a val
    have both := exact_OpenChildClassTransfer (functionClass Lc) s source output val fCmp
    exact ⟨fun h => f₁.2 (both.1 (f₀.1 h)),fun h => f₀.2 (both.2 (f₁.1 h))⟩
  · intro val
    have a₀ := exact_OpenLiteralArgumentClass (B := B) (Γ := Δ) Lc s dm cd fx ax val
    have a₁ := exact_OpenLiteralArgumentClass (B := B) (Γ := Δ) Lc s d c f a val
    have both := exact_OpenChildClassTransfer (argumentClass Lc) s source output val aCmp
    exact ⟨fun h => a₁.2 (both.1 (a₀.1 h)),fun h => a₀.2 (both.2 (a₁.1 h))⟩

#print axioms exact_FilteredAuxiliaryLeastCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassProofV1

