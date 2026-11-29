module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 b253b533fe680e5e39116a2f807341dd1ed2fee9e4b42e8ce4e62f56d20fd147. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel suc sucRelabel)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (exact_FunctionalRawRepackParser repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (makeUnary moveReport inputsRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem repackCases (B : Positive (Fin 1)) (n : Nat) :
    ∀ (α : Type) (Γ : List (Formula α)) (xs : Fin n → OTerm α) (goal : Formula α),
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raws : Fin n → OTerm β),
        (∀ h ∈ Γ, h.relabel j ∈ Δ) →
        (∀ i, D B Δ (unary parser (suc ((xs i).relabel j)) (raws i))) →
        D B Δ (goal.relabel j)) → D B Γ goal := by
  induction n with
  | zero =>
    intro α Γ xs goal use
    have out := use α id Γ Fin.elim0 (fun h member => by simpa only [renameIdentity] using member)
      (fun i => Fin.elim0 i)
    simpa only [renameIdentity] using out
  | succ n ih =>
    intro α Γ xs goal use
    apply programCases repack ![xs 0] goal
    intro β j Δ head keep h
    rw [inputsRename] at h
    have hPack : D B Δ (repackGraph head ((xs 0).relabel j)) := h
    have parsed : D B Δ (unary parser (suc ((xs 0).relabel j)) head) :=
      exact_FunctionalRawRepackParser head ((xs 0).relabel j) hPack
    apply ih β Δ (fun i => (xs i.succ).relabel j) (goal.relabel j)
    intro γ k Ω tail stay rest
    let ren := k ∘ j
    let rs : Fin (n+1) → OTerm γ := Fin.cons (head.relabel k) tail
    have keeps (f : Formula α) (here : f ∈ Γ) : f.relabel ren ∈ Ω := by
      simpa only [ren,formulaRelabelComposition] using stay _ (keep f here)
    have all (i : Fin (n+1)) : D B Ω (unary parser (suc ((xs i).relabel ren)) (rs i)) := by
      refine Fin.cases ?_ (fun l => ?_) i
      · have moved := moveReport k Ω stay parser (suc ((xs 0).relabel j)) head parsed
        simpa only [rs,Fin.cons_zero,ren,Term.relabel_relabel,sucRelabel] using moved
      · simpa only [rs,Fin.cons_succ,ren,Term.relabel_relabel] using rest l
    have out := use γ ren Ω rs keeps all
    simpa only [ren,formulaRelabelComposition] using out

private theorem parserPayload (raw code : OTerm α)
    (reported : D B Γ (unary parser (suc code) raw)) :
    D B Γ (unary parsedPayload code raw) :=
  makeUnary predecessor parser code raw (suc code) (predecessorSuccessor code) reported

theorem exact_OpenStatReplayPayload : OpenStatReplayPayload := by
  intro B α Γ q r f ann k base extras g args src dst ks rs ads left right goal
    numbered ordinary first second apLeft apRight use
  let xs : Fin 3 → OTerm α := ![ks,rs,ads]
  apply repackCases B 3 α Γ xs goal
  intro β j Δ raws keep each
  let kept := raws 0
  let removed := raws 1
  let added := raws 2
  have pKeeps : D B Δ (unary parser (suc (ks.relabel j)) kept) := each 0
  have pRemoves : D B Δ (unary parser (suc (rs.relabel j)) removed) := each 1
  have pAdds : D B Δ (unary parser (suc (ads.relabel j)) added) := each 2
  have oldLeft := moveReport j Δ keep parser (suc src) base first
  have oldRight := moveReport j Δ keep parser (suc dst) args second
  rw [sucRelabel] at oldLeft oldRight
  have leftRun := renameInto apLeft j Δ keep
  have rightRun := renameInto apRight j Δ keep
  rw [appendRename] at leftRun rightRun
  have reads : PhysicalStatBagReads B Δ (base.relabel j) (args.relabel j) kept removed added
      (src.relabel j) (dst.relabel j) (ks.relabel j) (rs.relabel j) (ads.relabel j)
      (left.relabel j) (right.relabel j) :=
    ⟨parserPayload _ _ oldLeft,parserPayload _ _ oldRight,parserPayload _ _ pKeeps,
      parserPayload _ _ pRemoves,parserPayload _ _ pAdds,leftRun,rightRun⟩
  refine use β j Δ kept removed added keep ⟨?_,?_,⟨refl _⟩,⟨refl _⟩⟩ pKeeps pRemoves pAdds reads
  · simpa only [eqnRelabel,labelOutput,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil,sucRelabel] using renameInto numbered j Δ keep
  · simpa only [eqnRelabel,markInput,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil] using renameInto ordinary j Δ keep

#print axioms exact_OpenStatReplayPayload

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadProofV1
