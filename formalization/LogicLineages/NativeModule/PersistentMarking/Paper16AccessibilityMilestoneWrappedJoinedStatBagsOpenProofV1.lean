module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen target SHA-256 73cda0a7e5220206cc12845aec28a686f2ff6d3cff7cdaa916e650738fa3dc3d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (moveReport inputsRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary z suc)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsProofV1 (exact_OpenPhysicalStatBags)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenTargetsV1

attribute [local irreducible] programGraph

private theorem parserCases (B : Positive (Fin 1)) (n : Nat) :
    ∀ (α : Type) (Γ : List (Formula α)) (xs : Fin n → OTerm α) (goal : Formula α),
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (values : Fin n → OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (∀ i, D B Δ (unary parsedPayload (values i) ((xs i).relabel j))) →
        D B Δ (goal.relabel j)) → D B Γ goal := by
  induction n with
  | zero =>
    intro α Γ xs goal use
    have result := use α id Γ Fin.elim0
      (fun f h => by simpa only [renameIdentity] using h) (fun i => Fin.elim0 i)
    simpa only [renameIdentity] using result
  | succ n ih =>
    intro α Γ xs goal use
    apply programCases parsedPayload ![xs 0] goal
    intro β j Δ head keep first
    rw [inputsRename] at first
    apply ih β Δ (fun i => (xs i.succ).relabel j) (goal.relabel j)
    intro γ k Ω tail stay rest
    let ren := k ∘ j
    have keeps (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
      simpa only [ren,formulaRelabelComposition] using stay _ (keep f h)
    let values : Fin (n+1) → OTerm γ := Fin.cons (head.relabel k) tail
    have all (i : Fin (n+1)) :
        D B Ω (unary parsedPayload (values i) ((xs i).relabel ren)) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · have carried := moveReport k Ω stay parsedPayload head ((xs 0).relabel j) first
        simpa only [values,Fin.cons_zero,ren,Term.relabel_relabel] using carried
      · simpa only [values,Fin.cons_succ,ren,Term.relabel_relabel] using rest i
    have result := use γ ren Ω values keeps all
    simpa only [ren,formulaRelabelComposition] using result

private theorem appendBothCases {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (kept removed added : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (left right : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (appendGraph left (kept.relabel j) (removed.relabel j)) →
      D B Δ (appendGraph right (kept.relabel j) (added.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCases append ![kept,removed] goal
  intro β j Δ left keep first
  rw [binaryInputsRename] at first
  apply programCases append ![kept.relabel j,added.relabel j] (goal.relabel j)
  intro γ k Ω right stay second
  rw [binaryInputsRename] at second
  let ren := k ∘ j
  have keeps (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f h)
  have carried := renameInto first k Ω stay
  rw [appendRename] at carried
  have result := use γ ren Ω (left.relabel k) right keeps
    (by simpa only [ren,Term.relabel_relabel] using carried)
    (by simpa only [ren,Term.relabel_relabel] using second)
  simpa only [ren,formulaRelabelComposition] using result

set_option maxHeartbeats 550000 in
theorem exact_OpenPhysicalStatBagsAt : OpenPhysicalStatBagsAt := by
  intro B α Γ q payload r f ann label base extras g target part kept removed added goal
    source targetNode payloadNode partition accepted use
  let tape : Fin 5 → OTerm α := ![base,target,kept,removed,added]
  apply parserCases B 5 α Γ tape goal
  intro β j Δ values keep reports
  apply appendBothCases (values 2) (values 3) (values 4) (goal.relabel j)
  intro γ k Ω left right stay appendLeft appendRight
  let ren := k ∘ j
  let src := (values 0).relabel k
  let dst := (values 1).relabel k
  let ks := (values 2).relabel k
  let rs := (values 3).relabel k
  let ads := (values 4).relabel k
  have keeps (h : Formula α) (hh : h ∈ Γ) : h.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep h hh)
  have all (i : Fin 5) : D B Ω (unary parsedPayload ((values i).relabel k) ((tape i).relabel ren)) := by
    have moved := moveReport k Ω stay parsedPayload (values i) ((tape i).relabel j) (reports i)
    simpa only [ren,Term.relabel_relabel] using moved
  have physical : PhysicalStatBagReads B Ω (base.relabel ren) (target.relabel ren) (kept.relabel ren)
      (removed.relabel ren) (added.relabel ren) src dst ks rs ads left right :=
    ⟨all 0,all 1,all 2,all 3,all 4,appendLeft,appendRight⟩
  have qEq := renameInto source ren Ω keeps
  simp only [eqnRelabel,labelOutput,rawConsRename,packedBodyRename,numeralRename,sucRelabel,
    List.map_cons,List.map_nil] at qEq
  have rEq := renameInto targetNode ren Ω keeps
  simp only [eqnRelabel,markInput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil] at rEq
  have payloadEq := renameInto payloadNode ren Ω keeps
  have partEq := renameInto partition ren Ω keeps
  simp only [eqnRelabel,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil] at payloadEq partEq
  have run := renameInto accepted ren Ω keeps
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at run
  have bags := exact_OpenPhysicalStatBags B γ Ω (q.relabel ren) (payload.relabel ren) (r.relabel ren)
    (f.relabel ren) (ann.relabel ren) (label.relabel ren) (base.relabel ren) (extras.relabel ren)
    (g.relabel ren) (target.relabel ren) (part.relabel ren) (kept.relabel ren) (removed.relabel ren)
    (added.relabel ren) src dst ks rs ads left right qEq rEq payloadEq partEq physical run
  have result := use γ ren Ω src dst ks rs ads left right keeps physical bags
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenPhysicalStatBagsAt

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenProofV1
