module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTagProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Choose the actual pair table after opening both literal packed field parsers.
Frozen target SHA-256 `8601787e4a2b00e76e5817690e4f56f6a30c980437b976c597734790c14b207b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (keyReports)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename rawConsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTagProofV1 (exact_PackedFieldsParserCases)
open Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1
  (exact_ExchangePredecessorReport exact_OpenExchangeStageProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1 (exact_OpenExchangeTermRoute)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)

attribute [local irreducible] ID1Completion.InternalControlGraph.programGraph

private theorem retainedBy
    {α β γ : Type} (j : α → β) (k : β → γ)
    {Γ : List (Formula α)} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (stay : ∀ p ∈ Δ, p.relabel k ∈ Ω) :
    ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Ω := by
  intro p h
  rw [← formulaRelabelComposition]
  exact stay _ (keep p h)

private theorem packedParsers {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (fs gs : List (OTerm α)) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f g : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc f) ((packedBody fs).relabel j)) →
      D B Δ (parserGraph (suc g) ((packedBody gs).relabel j)) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply exact_PackedFieldsParserCases B α Γ fs goal
  intro β j Δ f keep pf
  apply exact_PackedFieldsParserCases B β Δ (gs.map (fun a => a.relabel j)) (goal.relabel j)
  intro γ k Ω g stay pg
  let m := k ∘ j
  have maps (xs : List (OTerm α)) :
      (xs.map (fun t => t.relabel j)).map (fun t => t.relabel k) = xs.map (fun t => t.relabel m) := by
    simp only [List.map_map,Function.comp_def,Term.relabel_relabel,m]
  have first := renameInto pf k Ω stay
  rw [parserRename,sucRelabel,packedBodyRename,maps fs] at first
  have first' : D B Ω (parserGraph (suc (f.relabel k)) ((packedBody fs).relabel m)) := by
    rw [packedBodyRename]
    exact first
  have second' : D B Ω (parserGraph (suc g) ((packedBody gs).relabel m)) := by
    rw [packedBodyRename,← maps gs]
    exact pg
  rw [formulaRelabelComposition]
  exact use γ m Ω (f.relabel k) g (retainedBy j k keep stay) first' second'

theorem exact_PackedExchangePairCases : PackedExchangePairCases := by
  intro H Dec Bag left right B α Γ fs gs output goal a b R part use
  apply packedParsers fs gs goal
  intro β j Δ f g keep pf pg
  let fb := (packedBody fs).relabel j
  let gb := (packedBody gs).relabel j
  let p := exchangePredecessor (numeral left) fb (b.relabel j)
  have leftRaw : a.relabel j = rawCons (numeral left) fb := by
    simp only [a,packedEndpoint,rawConsRename,numeralRename,fb]
  have rightRaw : b.relabel j = rawCons (numeral right) gb := by
    simp only [b,packedEndpoint,rawConsRename,numeralRename,gb]
  have key : D B Δ (eqn (suc p) (pairTerm (a.relabel j) (b.relabel j))) := by
    rw [leftRaw]
    exact exact_ExchangePredecessorReport B β Δ (numeral left) fb (b.relabel j)
  apply programCases (scratchTable (constantOne 2) R) ![p,z,z] (goal.relabel j)
  intro γ k Ω old stay table
  simp only [tripleInputsRename,zRelabel] at table
  let m := k ∘ j
  let prior := p.relabel k
  have key' := renameInto key k Ω stay
  simp only [eqnRelabel,sucRelabel,typedPairRename,Term.relabel_relabel] at key'
  have fields₁ := renameInto pf k Ω stay
  have fields₂ := renameInto pg k Ω stay
  simp only [parserRename,sucRelabel] at fields₁ fields₂
  have eq₁ : a.relabel m = rawCons (numeral left) (fb.relabel k) := by
    rw [show m = k ∘ j from rfl,← Term.relabel_relabel,leftRaw,rawConsRename,numeralRename]
  have eq₂ : b.relabel m = rawCons (numeral right) (gb.relabel k) := by
    rw [show m = k ∘ j from rfl,← Term.relabel_relabel,rightRaw,rawConsRename,numeralRename]
  have same : D B Ω (eqn (suc prior) (pairTerm (a.relabel m) (b.relabel m))) := key'
  have read := keyReports prior old (a.relabel m) (b.relabel m) same
  have leftData := read.source
  have rightData := read.target
  rw [eq₁] at leftData
  rw [eq₂] at rightData
  let route := [(2,exchangeLambda),(4,exchangeOrdinary H Dec Bag),
    (5,exchangeNumbered H Bag),(6,exchangeAuxiliary)]
  have turn := exact_OpenExchangeTermRoute left right route B γ Ω ![prior,old,z,z]
    (fb.relabel k) (gb.relabel k) (f.relabel k) (g.relabel k) (output.relabel m)
    leftData rightData fields₁ fields₂
  have column := exact_OpenExchangeStageProjection true H Dec Bag B γ Ω
    (a.relabel m) (b.relabel m) prior old (output.relabel m) same table
  rw [formulaRelabelComposition]
  exact use γ m Ω prior old (retainedBy j k keep stay) same table read.source read.target
    (turn.symm.trans column.symm)

#print axioms exact_PackedExchangePairCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeProofV1
