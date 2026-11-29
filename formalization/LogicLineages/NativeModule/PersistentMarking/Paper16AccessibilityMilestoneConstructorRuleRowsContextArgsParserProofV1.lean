module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalRawConsUnionReportThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax belowInstantiate)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn emb z suc zRelabel sucRelabel bindEmbedding varBind sucSubst zSubst)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginalRawConsUnionReportThinProof (actualRawConsParser)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename unarySubst)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (argsGuard)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def parseTest : Program 1 := branch parser (constantZero 1) (constantOne 1)

private theorem parserPresentRename {β : Type} (raw : OTerm α) (j : α → β) :
    (parserPresent raw).relabel j = parserPresent (raw.relabel j) := by
  simp only [parserPresent,unaryRename,sucRelabel,zRelabel]

private theorem presentIntro (raw scratch : OTerm α) (seen : D B Γ (positiveGraph raw scratch)) :
    D B Γ (parserPresent raw) :=
  successorBranchIntro parser (constantZero 1) (constantOne 1)
    (suc z) scratch ![raw] seen (oneConstantValue ![raw])

private theorem movePresent (x y : OTerm α) (same : D B Γ (eqn x y))
    (seen : D B Γ (parserPresent x)) : D B Γ (parserPresent y) := by
  change D B Γ (programGraph parseTest (suc z) ![y])
  apply inputsTransport parseTest (suc z) ![x] ![y] _ seen
  intro i
  obtain rfl := Fin.eq_zero i
  exact same

theorem exact_OpenGuardedArgsParserCases : OpenGuardedArgsParserCases := by
  intro B α Γ raw goal seen use
  apply optionGraphCases parser ![raw] goal
  · intro β j Δ keep empty
    rw [oneRename] at empty
    have live := renameInto seen j Δ keep
    rw [parserPresentRename] at live
    let q := raw.relabel j
    have denied := zeroBranchElim parser (constantZero 1) (constantOne 1) (suc z) ![q] empty live
    obtain ⟨bad⟩ := valueUnique (constantZero 1) (suc z) z ![q] denied (constantZeroValue ![q])
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ scratch keep held
    rw [oneRename] at held
    exact use β j Δ scratch keep held

private def parserRow (A : Program 1) (raw : OTerm α) : Formula α :=
  (valid A raw).imp (parserPresent raw)

private def parserPredicate (A : Program 1) : Formula (α ⊕ Fin 1) :=
  parserRow A (.var (.inr 0))

private def parserEarlier (A : Program 1) (raw : OTerm α) : Formula α :=
  below (parserPredicate A) raw

private theorem rowSubst {β : Type} (A : Program 1) (raw : OTerm α) (tape : α → OTerm β) :
    (parserRow A raw).subst (fun a => emb (tape a)) = parserRow A (raw.subst tape) := by
  change ((unary A (suc z) raw).imp (unary parseTest (suc z) raw)).subst _ = _
  simp only [impSubst,unarySubst,sucSubst,zSubst] <;> rfl

private theorem rowRename {β : Type} (A : Program 1) (raw : OTerm α) (j : α → β) :
    (parserRow A raw).relabel j = parserRow A (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (parserRow A raw).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

private theorem earlierRename {β : Type} (A : Program 1) (raw : OTerm α) (j : α → β) :
    (parserEarlier A raw).relabel j = parserEarlier A (raw.relabel j) := by
  unfold parserEarlier
  rw [belowRename]
  unfold parserPredicate
  rw [rowRename]
  rfl

private theorem predicateAt (A : Program 1) (raw : OTerm α) :
    instantiate (parserPredicate A) (emb raw) = parserRow A raw := by
  rw [parserPredicate,instantiate,bindEmbedding,rowSubst]
  simp only [varBind]

private theorem predicateLift (A : Program 1) :
    lift (parserPredicate A (α := α)) = parserPredicate A (α := α ⊕ Fin 1) := by
  unfold lift parserPredicate
  rw [rowRename]
  rfl

private theorem moveEarlier (A : Program 1) (x y : OTerm α)
    (same : D B Γ (eqn x y)) (held : D B Γ (parserEarlier A x)) :
    D B Γ (parserEarlier A y) := by
  let motive : Formula (α ⊕ Fin 1) := below (lift (parserPredicate A)) (.var (.inr 0))
  have atRaw (q : OTerm α) : instantiate motive (emb q) = parserEarlier A q :=
    belowInstantiate (parserPredicate A) q
  obtain ⟨equal⟩ := same
  obtain ⟨report⟩ := held
  have atStart : Derivation B Γ (instantiate motive (emb x)) := by
    rw [atRaw]
    exact report
  have atEnd := Derivation.equalityElimination motive (emb x) (emb y) equal atStart
  exact ⟨by simpa only [atRaw] using atEnd⟩

private theorem useEarlier (A : Program 1) (parent child : OTerm α)
    (earlier : D B Γ (parserEarlier A parent)) (lower : D B Γ (ltF child parent))
    (accepted : D B Γ (valid A child)) : D B Γ (parserPresent child) := by
  obtain ⟨rule⟩ := earlier
  obtain ⟨less⟩ := lower
  obtain ⟨admittedProof⟩ := accepted
  have use := Derivation.universalElimination (emb child) rule
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (parent.relabel Sum.inl)).imp (parserPredicate A)) (emb child)) at use
  rw [belowElimSyntax,predicateAt] at use
  exact ⟨Derivation.implicationElimination (Derivation.implicationElimination use less) admittedProof⟩

private theorem consPresent (head tail : OTerm α) (seen : D B Γ (parserPresent tail)) :
    D B Γ (parserPresent (rawCons head tail)) := by
  let goal := parserPresent (rawCons head tail)
  apply exact_OpenGuardedArgsParserCases B α Γ tail goal seen
  intro β j Δ scratch _ parsed
  apply programCases consCode ![head.relabel j,scratch] (goal.relabel j)
  intro γ k Ξ out keep packed
  rw [binaryInputsRename] at packed
  have original := renameInto parsed k Ξ keep
  change D B Ξ ((parserGraph (suc scratch) (tail.relabel j)).relabel k) at original
  simp only [parserGraph,programRename,oneRename,sucRelabel,Term.relabel_relabel] at original
  rw [formulaRelabelComposition]
  simp only [goal,parserPresentRename,rawConsRename]
  exact presentIntro _ out (actualRawConsParser (head.relabel (k ∘ j))
    (tail.relabel (k ∘ j)) (scratch.relabel k) out original
    (by simpa only [Term.relabel_relabel] using packed))

private theorem parseStep (Ann Ty Head Arrow : Program 1) (raw : OTerm α)
    (prior : D B Γ (parserEarlier (argsGuard Ann Ty Head Arrow) raw))
    (accepted : D B Γ (valid (argsGuard Ann Ty Head Arrow) raw)) :
    D B Γ (parserPresent raw) := by
  let A := argsGuard Ann Ty Head Arrow
  apply exact_GuardArgumentCases Ann Ty Head Arrow B α Γ raw (parserPresent raw) accepted
  · exact movePresent z raw ⟨symm (Derivation.hypothesis List.mem_cons_self)⟩
      (presentIntro z z exact_OriginalSparseParserNil)
  · intro β j Δ head tail keep same admitted
    let shape := rawCons head tail
    let old := raw.relabel j
    have earlier := renameInto prior j Δ keep
    rw [earlierRename] at earlier
    obtain ⟨children⟩ := admitted
    have tailPresent := useEarlier A shape tail (moveEarlier A old shape same earlier)
      (exact_OpenRawConsBounds B β Δ head tail).2 ⟨Derivation.conjunctionRight children⟩
    rw [parserPresentRename]
    exact movePresent shape old (same.map symm) (consPresent head tail tailPresent)

theorem exact_OpenGuardedArgsParser : OpenGuardedArgsParser := by
  intro Ann Ty Head Arrow B α Γ raw accepted
  let A := argsGuard Ann Ty Head Arrow
  let motivate : Formula (α ⊕ Fin 1) := parserPredicate A
  let q : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have step : D B (below (lift motivate) q :: Γ.map weaken) motivate := by
    change D B (below (lift (parserPredicate A (α := α))) q :: Γ.map weaken)
      ((valid A q).imp (parserPresent q))
    rw [predicateLift]
    apply Nonempty.map Derivation.implicationIntroduction
    exact parseStep Ann Ty Head Arrow q
      ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motivate step
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (parserPredicate A) (emb raw)) at here
  rw [predicateAt] at here
  exact accepted.map (Derivation.implicationElimination here)

#print axioms exact_OpenGuardedArgsParserCases
#print axioms exact_OpenGuardedArgsParser
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
