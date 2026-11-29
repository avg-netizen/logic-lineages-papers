module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalParserSupportProof

/-! Frozen f0838031. The actual original budgets all run in one
continuation with the exact source-selected cap. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalParserSupportProof (programsCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm insertionCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)

attribute [local irreducible] programGraph

theorem addressLimitRename {α β : Type} (cap ctx ty : OTerm α) (j : α → β) :
    (addressCapTerm cap ctx ty).relabel j =
      addressCapTerm (cap.relabel j) (ctx.relabel j) (ty.relabel j) := by
  simp only [addressCapTerm,addressRename]

theorem rowLimitRename {α β : Type} (cap ctx ty fuel : OTerm α) (j : α → β) :
    (insertionCapTerm cap ctx ty fuel).relabel j =
      insertionCapTerm (cap.relabel j) (ctx.relabel j) (ty.relabel j) (fuel.relabel j) := by
  simp only [insertionCapTerm,tripleTerm,rawConsRename,numeralRename,packedBodyRename,
    List.map_cons,List.map_nil,addressLimitRename]

private theorem keepTwo {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

theorem exact_OpenStatBudgetReports : OpenStatBudgetReports := by
  intro B α Γ cap ctx ty goal use
  let ps : Fin 2 → Program 1 := ![wrappedWitnessProgram,statPathFuel]
  apply programsCases ps ![cap] goal
  intro β j Δ out keep computed
  let c := cap.relabel j
  let g := ctx.relabel j
  let t := ty.relabel j
  let W := out 0
  let P := out 1
  have wrapRun : D B Δ (programGraph wrappedWitnessProgram W
      (fun i : Fin 1 => ((![cap] : Fin 1 → OTerm α) i).relabel j)) := computed 0
  have pathRun : D B Δ (programGraph statPathFuel P
      (fun i : Fin 1 => ((![cap] : Fin 1 → OTerm α) i).relabel j)) := computed 1
  have wrap : D B Δ (unary wrappedWitnessProgram W c) := by
    simpa only [unary,inputsRename,c] using wrapRun
  have path : D B Δ (unary statPathFuel P c) := by
    simpa only [unary,inputsRename,c] using pathRun
  apply programCases statRepeat ![c,addressCapTerm c g t] (goal.relabel j)
  intro γ k Ω keys stay keyRun
  rw [binaryInputsRename,addressLimitRename] at keyRun
  apply programCases statRepeat ![c.relabel k,insertionCapTerm (c.relabel k) (g.relabel k) (t.relabel k) (P.relabel k)]
    ((goal.relabel j).relabel k)
  intro δ m Ξ rows carry rowRun
  rw [binaryInputsRename,rowLimitRename] at rowRun
  let fromΔ := m ∘ k
  let ren := fromΔ ∘ j
  let temp := keepTwo stay carry
  have actual : StatBudgetReports B Ξ (cap.relabel ren) (ctx.relabel ren) (ty.relabel ren)
      (W.relabel fromΔ) (P.relabel fromΔ) (keys.relabel m) rows := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [unaryRename,c,ren,Term.relabel_relabel] using renameInto wrap fromΔ Ξ temp
    · simpa only [unaryRename,c,ren,Term.relabel_relabel] using renameInto path fromΔ Ξ temp
    · simpa only [programRename,binaryInputsRename,addressLimitRename,c,g,t,ren,fromΔ,
        Term.relabel_relabel,Function.comp_assoc] using renameInto keyRun m Ξ carry
    · simpa only [c,g,t,fromΔ,ren,Term.relabel_relabel,Function.comp_assoc] using rowRun
  have done := use δ ren Ξ (W.relabel fromΔ) (P.relabel fromΔ) (keys.relabel m) rows (keepTwo keep temp) actual
  simpa only [ren,fromΔ,formulaRelabelComposition,Function.comp_assoc] using done

#print axioms exact_OpenStatBudgetReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1
