module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target 2a871afb. Repack the actual newly chosen row at each
positive slot. A rejected slot preserves the exact tail projection. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListExtendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress prependSlot)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1 (exact_OpenPrependSlotShape)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1 (moveData skipData consData)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1 (insertIntro insertRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem tape (a b : OTerm α) :
    (![a,b] : Fin 2 → OTerm α) = Fin.cons a (Fin.cons b Fin.elim0) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem tripleRename {β : Type} (tag : Nat) (a b c : OTerm α) (j : α → β) :
    (tripleTerm tag a b c).relabel j = tripleTerm tag (a.relabel j) (b.relabel j) (c.relabel j) := by
  simp only [tripleTerm,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

theorem moveProvider {β : Type} (L path : Program 3) (types : List Nat)
    (ctx added removedKeys H : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (prove : PhysicalInsertRowsInScope B Γ L path types ctx added removedKeys H) :
    PhysicalInsertRowsInScope B Δ L path types (ctx.relabel j) (added.relabel j) (removedKeys.relabel j) (H.relabel j) := by
  intro γ k Ω source key goal stay member mapped use
  apply prove γ (k ∘ j) Ω source key goal (keepTwo keep stay)
  · simpa only [Term.relabel_relabel] using member
  · simpa only [Term.relabel_relabel] using mapped
  intro δ m Ξ dom cert retain domMember checked bound
  exact use δ m Ξ dom cert retain
    (by simpa only [Term.relabel_relabel,Function.comp_assoc] using domMember) checked
    (by simpa only [Term.relabel_relabel,Function.comp_assoc] using bound)

set_option maxHeartbeats 1050000 in
private theorem buildPresent (L path : Program 3) (types : List Nat)
    (ctx original removed removedKeys H current seed tail mapped next key rows raw count bound : OTerm α)
    (member : D B Γ (memberGraph original seed))
    (picked : D B Γ (programGraph (childAddress L types) (suc key) ![ctx,seed]))
    (input : D B Γ (consGraph current seed tail))
    (output : D B Γ (consGraph mapped (suc key) next))
    (pool : D B Γ (unary parser (suc removedKeys) removed))
    (prior : D B Γ (StatInsertListData path tail next removed H rows raw count bound))
    (prove : PhysicalInsertRowsInScope B Γ L path types ctx original removedKeys H) :
    D B Γ (StatInsertList path current mapped removed H) := by
  let goal := StatInsertList path current mapped removed H
  apply prove α id Γ seed key goal (by intro f hf; simpa only [renameIdentity] using hf)
    (by simpa only [Term.relabel_id] using member)
    (by simpa only [Term.relabel_id] using picked)
  intro β j Δ dom cert keep found edge below
  let target := suc (key.relabel j)
  let row := tripleTerm 4 target dom cert
  apply programCases consCode ![row,rows.relabel j] (goal.relabel j)
  intro γ k Ω newRows stay ran
  rw [binaryInputsRename] at ran
  let ren := k ∘ j
  have retain := keepTwo keep stay
  let c := current.relabel ren
  let p := seed.relabel ren
  let tl := tail.relabel ren
  let m := mapped.relabel ren
  let n := next.relabel ren
  let r := removed.relabel ren
  let rs := removedKeys.relabel ren
  let H' := H.relabel ren
  let a := rows.relabel ren
  let raw' := raw.relabel ren
  let count' := count.relabel ren
  let bound' := bound.relabel ren
  let tgt := suc (key.relabel ren)
  let dom' := dom.relabel k
  let cert' := cert.relabel k
  have inserted : D B Ω (consGraph newRows (tripleTerm 4 tgt dom' cert') a) := by
    simpa only [consGraph,tape,row,target,tripleRename,sucRelabel,tgt,dom',cert',a,ren,Term.relabel_relabel] using ran
  have oldCell := renameInto input ren Ω retain
  rw [consGraphRename] at oldCell
  have newCell := renameInto output ren Ω retain
  rw [consGraphRename,sucRelabel] at newCell
  have pars := renameInto pool ren Ω retain
  rw [unaryRename,sucRelabel] at pars
  have mem := renameInto found k Ω stay
  rw [graphRename] at mem
  have accepted := renameInto edge k Ω stay
  simp only [acceptsRename,sucRelabel] at accepted
  have major := renameInto below k Ω stay
  simp only [orderRename,tripleRename,sucRelabel] at major
  have previous := moveData path tail next removed H rows raw count bound ren Ω retain prior
  have changed := consData path c p tl m n r rs H' a raw' count' bound' newRows tgt dom' cert'
    oldCell newCell inserted pars
    (by simpa only [rs,ren,Term.relabel_id,Term.relabel_relabel] using mem)
    (by simpa only [tgt,ren,Term.relabel_relabel] using accepted)
    (by simpa only [H',tgt,dom',cert',ren,Term.relabel_id,Term.relabel_relabel] using major) previous
  have result := insertIntro path c m r H' newRows _ _ _ changed
  simpa only [goal,renameIdentity,formulaRelabelComposition,insertRename,ren,c,m,r,H',Term.relabel_relabel] using result

set_option maxHeartbeats 1050000 in
theorem extendData (L path : Program 3) (types : List Nat)
    (ctx original removed removedKeys H current seed tail mapped next rows raw count bound : OTerm α)
    (member : D B Γ (memberGraph original seed))
    (input : D B Γ (consGraph current seed tail))
    (step : D B Γ (programGraph (prependSlot L types) mapped ![seed,next,ctx]))
    (pool : D B Γ (unary parser (suc removedKeys) removed))
    (prior : D B Γ (StatInsertListData path tail next removed H rows raw count bound))
    (prove : PhysicalInsertRowsInScope B Γ L path types ctx original removedKeys H) :
    D B Γ (StatInsertList path current mapped removed H) := by
  apply exact_OpenPrependSlotShape L types B α Γ seed next ctx mapped (StatInsertList path current mapped removed H) step
  · intro β j Δ keep _ same
    rw [insertRename]
    have cell := renameInto input j Δ keep
    rw [consGraphRename] at cell
    have old := moveData path tail next removed H rows raw count bound j Δ keep prior
    have returned := skipData path (current.relabel j) (seed.relabel j) (tail.relabel j) (mapped.relabel j)
      (next.relabel j) (removed.relabel j) (H.relabel j) (rows.relabel j) (raw.relabel j)
      (count.relabel j) (bound.relabel j) cell same old
    exact insertIntro path (current.relabel j) (mapped.relabel j) (removed.relabel j) (H.relabel j)
      (rows.relabel j) (raw.relabel j) _ _ returned
  · intro β j Δ key keep picked seen
    rw [insertRename]
    have cell := renameInto input j Δ keep
    rw [consGraphRename] at cell
    have found := renameInto member j Δ keep
    rw [graphRename] at found
    have ready := renameInto pool j Δ keep
    rw [unaryRename,sucRelabel] at ready
    have still := moveData path tail next removed H rows raw count bound j Δ keep prior
    exact buildPresent L path types (ctx.relabel j) (original.relabel j) (removed.relabel j) (removedKeys.relabel j)
      (H.relabel j) (current.relabel j) (seed.relabel j) (tail.relabel j) (mapped.relabel j) (next.relabel j) key
      (rows.relabel j) (raw.relabel j) (count.relabel j) (bound.relabel j)
      found picked cell seen ready still (moveProvider L path types ctx original removedKeys H j Δ keep prove)

#print axioms moveProvider
#print axioms extendData

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListExtendProofV1
