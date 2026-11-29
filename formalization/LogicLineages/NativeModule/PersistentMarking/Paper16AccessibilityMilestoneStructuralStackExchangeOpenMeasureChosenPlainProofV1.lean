module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Introduce the actual chosen memo above the physical term-measure
report on all original nonauxiliary constructors. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChosenPlainProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalCoverSelectedValidityTargets (layout headerAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverProofV1 (exact_ChosenMeasurePlain)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedProofV1 (exact_ChosenMeasureNamed)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fields2 {β : Type} (fields : List β) (len : fields.length = 2) :
    ∃ a b, fields = [a,b] := by
  cases fields with
  | nil => simp at len
  | cons a rest =>
    cases rest with
    | nil => simp at len
    | cons b tail =>
      cases tail with
      | nil => exact ⟨a,b,rfl⟩
      | cons c suffix => simp at len

private theorem plainPacked (F : Program 1) (tag arity : Nat) (fs : List (OTerm α)) (m : OTerm α)
    (hit : (tag,arity) ∈ layout) (len : fs.length = arity) (nonAux : tag ≠ 6)
    (held : D B Γ (unary (actualTermMeasure F) m (rawCons (numeral tag) (packedBody fs)))) :
    D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F))) m (rawCons (numeral tag) (packedBody fs))) := by
  by_cases free : tag = 0
  · subst tag
    have two : arity = 2 := by simpa [layout] using hit
    obtain ⟨ty,i,rfl⟩ := fields2 fs (len.trans two)
    exact exact_ChosenMeasureNamed F false B α Γ ty i m held
  · by_cases bound : tag = 1
    · subst tag
      have two : arity = 2 := by simpa [layout] using hit
      obtain ⟨ty,i,rfl⟩ := fields2 fs (len.trans two)
      exact exact_ChosenMeasureNamed F true B α Γ ty i m held
    · exact exact_ChosenMeasurePlain F B α Γ tag fs m free bound nonAux held

theorem exact_OpenChosenPlainMeasureReport (P : ExchangeImagePrograms) (F : Program 1) (q m : OTerm α)
    (sourceSyntax : D B Γ (unary (imageSyntax P true) (suc z) q))
    (plain : D B Γ (unary termShape z q))
    (physical : D B Γ (unary (actualTermMeasure F) m q)) :
    D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F))) m q) := by
  let S := imageSyntax P true
  let M := chosenMeasure (namedMeasureBase (actualTermMeasure F))
  let goal := unary M m q
  have headers := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1) B α Γ q sourceSyntax
  apply exact_OpenCoverOriginalHeaderCases S layout B α Γ q goal sourceSyntax headers
  intro tag arity hit β j Δ fs keep len _ same literal _
  let a := q.relabel j
  let value := m.relabel j
  let packed := rawCons (numeral tag) (packedBody fs)
  simp only [goal,exchangeImageUnaryRename]
  by_cases aux : tag = 6
  · subst tag
    have four : arity = 4 := by simpa [layout] using hit
    rw [four] at literal
    have yes : D B Δ (unary termShape (suc z) a) := literal
    have no := exchangeImageFork j Δ keep plain
    simp only [exchangeImageUnaryRename,zRelabel] at no
    obtain ⟨bad⟩ := valueUnique termShape (suc z) z ![a] yes no
    exact ⟨.explosion (sucNeZeroApply bad)⟩
  · have measured := exchangeImageFork j Δ keep physical
    simp only [exchangeImageUnaryRename] at measured
    have known := exchangeImageUnaryTape (actualTermMeasure F) a packed value same measured
    have reported := plainPacked F tag arity fs value hit len aux known
    exact exchangeImageUnaryTape M packed a value (same.map symm) reported

#print axioms exact_OpenChosenPlainMeasureReport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChosenPlainProofV1
