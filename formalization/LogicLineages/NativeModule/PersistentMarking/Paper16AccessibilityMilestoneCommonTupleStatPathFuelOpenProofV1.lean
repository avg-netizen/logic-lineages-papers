module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCompareProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target fb6437be4eaafba10ce8c480af10ca041fbd9c856321bb10000444f02f3b1a8b. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue programRename valueUnique)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary edgeCodeTerm hopCodeTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename edgeCodeRename rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatCompareProofV1 (exact_OpenStatRepeatBothWeak)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)
open Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenTargetsV1
attribute [local irreducible] programGraph

private theorem hopCodeRename {α β : Type} (t q w r : OTerm α) (j : α → β) :
    (hopCodeTerm t q w r).relabel j =
      hopCodeTerm (t.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) := by
  simp only [hopCodeTerm,rawConsRename,edgeCodeRename,sucRelabel,ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel]

theorem exact_OpenStatPathFuelReport : OpenStatPathFuelReport := by
  intro B α Γ cap witness bound wrapped repeated
  let raw : Program 1 := .projection 0
  let nil : Program 1 := constantZero 1
  let edgeTail : Program 1 := consOf wrappedWitnessProgram nil
  let edgeLast : Program 1 := consOf raw edgeTail
  let edgeFields : Program 1 := consOf raw edgeLast
  let edge : Program 1 := consOf (literal 1 1) edgeFields
  let hopTail : Program 1 := consOf edge nil
  let hopFields : Program 1 := consOf raw hopTail
  let hop : Program 1 := consOf (literal 1 2) hopFields
  let run : Program 1 := .composition statRepeat ![.succ,hop]
  let xs : Fin 1 → OTerm α := ![cap]
  have zero : D B Γ (programGraph nil z xs) := constantZeroValue xs
  have capRead : D B Γ (programGraph raw cap xs) := projectionValue 0 xs
  have tailRun : D B Γ (programGraph edgeTail (rawCons witness z) xs) :=
    consOfGraph wrappedWitnessProgram nil witness z xs wrapped zero
  have lastRun : D B Γ (programGraph edgeLast (rawCons cap (rawCons witness z)) xs) :=
    consOfGraph raw edgeTail cap (rawCons witness z) xs capRead tailRun
  have fieldsRun : D B Γ (programGraph edgeFields (rawCons cap (rawCons cap (rawCons witness z))) xs) :=
    consOfGraph raw edgeLast cap (rawCons cap (rawCons witness z)) xs capRead lastRun
  have edgeRun : D B Γ (programGraph edge (edgeCodeTerm cap witness cap) xs) := by
    simpa only [edgeCodeTerm,edge,numeral] using consOfGraph (literal 1 1) edgeFields
      (numeral 1) (rawCons cap (rawCons cap (rawCons witness z))) xs (literalGraph 1 xs) fieldsRun
  have hopTailRun : D B Γ (programGraph hopTail (rawCons (edgeCodeTerm cap witness cap) z) xs) :=
    consOfGraph edge nil (edgeCodeTerm cap witness cap) z xs edgeRun zero
  have hopFieldsRun : D B Γ (programGraph hopFields (rawCons cap (rawCons (edgeCodeTerm cap witness cap) z)) xs) :=
    consOfGraph raw hopTail cap (rawCons (edgeCodeTerm cap witness cap) z) xs capRead hopTailRun
  have hopRun : D B Γ (programGraph hop (hopCodeTerm cap cap witness cap) xs) := by
    simpa only [hopCodeTerm,hop,numeral] using consOfGraph (literal 1 2) hopFields
      (numeral 2) (rawCons cap (rawCons (edgeCodeTerm cap witness cap) z)) xs (literalGraph 2 xs) hopFieldsRun
  have runReport : D B Γ (programGraph run bound xs) := by
    apply compositionValue statRepeat (![.succ,hop] : Fin 2 → Program 1)
      bound xs ![suc cap,hopCodeTerm cap cap witness cap] repeated
    intro i
    exact Fin.cases (successorValue xs) (Fin.cases hopRun (fun noIndex => Fin.elim0 noIndex)) i
  have final : D B Γ (programGraph (.composition .succ (fun _ : Fin 1 => run)) (suc bound) xs) := by
    apply compositionValue .succ (fun _ : Fin 1 => run) (suc bound) xs ![bound] (successorValue ![bound])
    intro i
    obtain rfl := Fin.eq_zero i
    exact runReport
  have oneRun : (fun _ : Fin 1 => run) = ![run] := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [oneRun] at final
  simpa only [unary,statPathFuel,statRepeat,raw,nil,edgeTail,edgeLast,edgeFields,edge,hopTail,hopFields,hop,run,xs] using final

theorem exact_OpenStatPathWithinOriginalFuel : OpenStatPathWithinOriginalFuel := by
  intro B α Γ cap witness fuel count hop bound certificate wrapped actual countBound hopBound scan small
  let H := hopCodeTerm cap cap witness cap
  apply programCases statRepeat ![suc cap,H] (ltF certificate fuel)
  intro β j Δ major keep computed
  simp only [binaryInputsRename,sucRelabel,hopCodeRename,H] at computed
  rw [orderRename]
  have wrapped' := renameInto wrapped j Δ keep
  rw [unaryRename] at wrapped'
  have actual' := renameInto actual j Δ keep
  rw [unaryRename] at actual'
  have count' := renameInto countBound j Δ keep
  simp only [orderRename,sucRelabel] at count'
  have hop' := renameInto hopBound j Δ keep
  simp only [orderRename,sucRelabel,hopCodeRename] at hop'
  have scan' := renameInto scan j Δ keep
  rw [programRename,binaryInputsRename] at scan'
  have small' := renameInto small j Δ keep
  rw [orderRename,sucRelabel] at small'
  let h := hopCodeTerm (cap.relabel j) (cap.relabel j) (witness.relabel j) (cap.relabel j)
  have compare := exact_OpenStatRepeatBothWeak B β Δ (count.relabel j) (suc (cap.relabel j))
    (hop.relabel j) h (bound.relabel j) major count' hop' scan' computed
  obtain ⟨below⟩ := weakTrans (certificate.relabel j) (bound.relabel j) major small' compare
  have made := exact_OpenStatPathFuelReport B β Δ (cap.relabel j) (witness.relabel j) major wrapped' computed
  obtain ⟨equal⟩ := valueUnique statPathFuel (fuel.relabel j) (suc major) ![cap.relabel j] actual' made
  exact ⟨orderRight _ (symm equal) below⟩
#print axioms exact_OpenStatPathFuelReport
#print axioms exact_OpenStatPathWithinOriginalFuel
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenProofV1
