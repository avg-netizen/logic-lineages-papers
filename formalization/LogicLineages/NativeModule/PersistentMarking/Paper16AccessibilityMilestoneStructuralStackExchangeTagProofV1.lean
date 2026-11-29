module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalRawConsUnionReportThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalConsUnionReportBuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumeralEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Original packed-field parsing and exact literal tag reports on the selected pair stage.
Frozen target SHA-256 `99be9673f322a8d04e8925cebd11688b50aa37a2daa52905f684b3fcb420bef8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTagProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero branch)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestEvaluationProof (exactEqualityEvaluation)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalNumeralEvaluationProof (actualOriginalNumeralEvaluation)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalOriginalRawConsUnionReportThinProof (actualRawConsParser)
open NumberedWindowInternalConsUnionReportBuildProof (Report)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (tagAt)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
  (exchangeConjunctionZeroLeft exchangeConjunctionZeroRight)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_PackedFieldsParserCases : PackedFieldsParserCases := by
  intro B α Γ fields
  induction fields with
  | nil =>
    intro goal use
    have keep (p : Formula α) (hp : p ∈ Γ) : p.relabel id ∈ Γ := by
      rw [renameIdentity]
      exact hp
    have result := use α id Γ z keep (by exact exact_OriginalSparseParserNil)
    simpa only [renameIdentity] using result
  | cons head rest smaller =>
    intro goal use
    apply smaller goal
    intro β j Δ scratch keep parsed
    let h := head.relabel j
    apply programCases consCode ![h,scratch] (goal.relabel j)
    intro γ k Ξ out stay packed
    simp only [binaryInputsRename] at packed
    have parsed' := renameInto parsed k Ξ stay
    simp only [parserRename,sucRelabel,packedBodyRename,List.map_map] at parsed'
    have next := actualRawConsParser (h.relabel k)
      (packedBody (rest.map (fun t => (t.relabel j).relabel k)))
      (scratch.relabel k) out parsed' packed
    let f := k ∘ j
    have retained (p : Formula α) (hp : p ∈ Γ) : p.relabel f ∈ Ξ := by
      rw [show f = k ∘ j from rfl,← formulaRelabelComposition]
      exact stay _ (keep p hp)
    rw [formulaRelabelComposition]
    exact use γ f Ξ out retained (by
      simpa only [f,h,Report,parserGraph,Term.relabel_relabel,List.map_cons,packedBody] using next)

private theorem numeralEquality {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (a b : Nat) :
    G B Γ equalityTest (if a = b then suc z else z) ![numeral a,numeral b] := by
  let xs := a ::ᵥ b ::ᵥ nil
  have row := actualOriginalNumeralEvaluation B 2 equalityTest xs α
  have args : (fun i : Fin 2 => (numeral (xs.get i) : OTerm α)) = ![numeral a,numeral b] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  rw [args,exactEqualityEvaluation a b] at row
  by_cases same : a = b
  · rw [if_pos same] at row ⊢
    simp only [G,programGraph]
    exact row.map (fun d => weakenClosed d Γ)
  · rw [if_neg same] at row ⊢
    simp only [G,programGraph]
    exact row.map (fun d => weakenClosed d Γ)

theorem exact_ExchangeTagReport : ExchangeTagReport := by
  intro want actual p B α Γ xs body scratch raw parse
  let h := unaryAfter cellHead p
  let flag := unaryAfter cellGood p
  let fieldTail := unaryAfter cellTail p
  let selector := literal 4 want
  let cmp := binaryAfter equalityTest h selector
  let packed := rawCons (numeral actual) body
  have both := canonicalCell (body := B) (Γ := Γ) (numeral actual) body
  obtain ⟨facts⟩ := both
  have header := unaryGraph cellHead p (numeral actual) packed xs
    ⟨.conjunctionLeft (.conjunctionRight facts)⟩ raw
  have present := unaryGraph cellGood p (suc z) packed xs ⟨.conjunctionLeft facts⟩ raw
  have tail := unaryGraph cellTail p body packed xs ⟨.conjunctionRight (.conjunctionRight facts)⟩ raw
  have compares := binaryGraph equalityTest h selector (if actual = want then suc z else z)
    (numeral actual) (numeral want) xs (numeralEquality actual want) header (literalGraph want xs)
  have bodyParse := unaryGraph parser fieldTail (suc scratch) body xs parse tail
  have bodyFlag := successorBranchIntro (unaryAfter parser fieldTail) (constantZero 4) (constantOne 4)
    (suc z) scratch xs bodyParse (oneConstantValue xs)
  change G B Γ (ID1Completion.InternalAcceptance.conjunction flag
    (ID1Completion.InternalAcceptance.conjunction cmp
      (branch (unaryAfter parser fieldTail) (constantZero 4) (constantOne 4))))
    (if actual = want then suc z else z) xs
  by_cases same : actual = want
  · rw [if_pos same] at compares ⊢
    exact conjunctionAccept flag _ xs present (conjunctionAccept cmp _ xs compares bodyFlag)
  · rw [if_neg same] at compares ⊢
    let goodBody := branch (unaryAfter parser fieldTail) (constantZero 4) (constantOne 4)
    have bad := exchangeConjunctionZeroLeft cmp goodBody xs compares
    exact exchangeConjunctionZeroRight flag _ xs bad

#print axioms exact_PackedFieldsParserCases
#print axioms exact_ExchangeTagReport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTagProofV1
