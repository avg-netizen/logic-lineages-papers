module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListExtendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen 2a871afb. Original object list induction retains the actual
canonical address map, raw sparse insertion rows and genuine count. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember tailMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots prependSlot)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk mp impI andI)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1 (exact_OpenAddressSlotsCons exact_AddressSlotsNilRead)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListExtendProofV1 (moveProvider extendData)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1 (nilData)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem subsetId (pool : OTerm α) : D B Γ (subsetAt pool pool) := by
  apply subsetIntro
  intro β j Δ elt _
  apply impI
  exact hyp

private theorem subsetTail (current seed tail orig : OTerm α)
    (cell : D B Γ (consGraph current seed tail)) (sub : D B Γ (subsetAt current orig)) :
    D B Γ (subsetAt tail orig) := by
  apply subsetIntro
  intro β j Δ elt keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have carried := renameInto sub j Δ keep
  rw [subsetRename] at carried
  apply impI
  exact mp (wk (subsetUse (current.relabel j) (orig.relabel j) elt carried))
    (tailMember (current.relabel j) (seed.relabel j) (tail.relabel j) elt (wk c) hyp)

private theorem baseRow (L path : Program 3) (types : List Nat) (ctx added removed H : OTerm α) :
    D B Γ (listRow L path types z ctx added removed H) := by
  apply listIntro
  intro β j Δ out _
  simp only [listClause,zRelabel]
  apply impI
  apply impI
  let tape := programGraph (addressSlots L types) out ![z,ctx.relabel j]
  let scope := subsetAt z (added.relabel j) :: tape :: Δ
  have seen : D B scope tape := wk hyp
  have read := exact_AddressSlotsNilRead L types B β scope (ctx.relabel j) out seen
  exact insertIntro path z out (removed.relabel j) (H.relabel j) z z z z
    (nilData path out (removed.relabel j) (H.relabel j) read)

set_option maxHeartbeats 1100000 in
private theorem fromCurrentCons (L path : Program 3) (types : List Nat)
    (current seed tail ctx added removed removedKeys H out : OTerm α)
    (cell : D B Γ (consGraph current seed tail))
    (prior : D B Γ (listRow L path types tail ctx added removed H))
    (included : D B Γ (subsetAt current added))
    (mapped : D B Γ (programGraph (addressSlots L types) out ![current,ctx]))
    (pool : D B Γ (unary parser (suc removedKeys) removed))
    (prove : PhysicalInsertRowsInScope B Γ L path types ctx added removedKeys H) :
    D B Γ (StatInsertList path current out removed H) := by
  let goal := StatInsertList path current out removed H
  have validTail := subsetTail current seed tail added cell included
  have validHead := mp (subsetUse current added seed included) (headMember current seed tail seed cell ⟨refl seed⟩)
  apply exact_OpenAddressSlotsCons L types B α Γ current seed tail ctx out goal cell mapped
  intro β j Δ next keep tailMap step
  have old := renameInto prior j Δ keep
  rw [listRename] at old
  have sub := renameInto validTail j Δ keep
  rw [subsetRename] at sub
  have seen := mp (mp (listUse L path types (tail.relabel j) (ctx.relabel j) (added.relabel j)
    (removed.relabel j) (H.relabel j) next old) tailMap) sub
  apply insertCases path (tail.relabel j) next (removed.relabel j) (H.relabel j) (goal.relabel j) seen
  intro γ k Ω rows raw count bound stay built
  let ren := k ∘ j
  have ready := keepTwo keep stay
  have field := renameInto validHead ren Ω ready
  rw [graphRename] at field
  have input := renameInto cell ren Ω ready
  rw [consGraphRename] at input
  have read := renameInto pool ren Ω ready
  rw [unaryRename,sucRelabel] at read
  have route := renameInto step k Ω stay
  simp only [programRename,tripleInputsRename] at route
  have produced := extendData L path types (ctx.relabel ren) (added.relabel ren) (removed.relabel ren)
    (removedKeys.relabel ren) (H.relabel ren) (current.relabel ren) (seed.relabel ren) (tail.relabel ren)
    (out.relabel ren) (next.relabel k) rows raw count bound field input
    (by simpa only [ren,Term.relabel_relabel] using route) read
    (by simpa only [ren,Term.relabel_relabel] using built)
    (moveProvider L path types ctx added removedKeys H ren Ω ready prove)
  simpa only [goal,formulaRelabelComposition,ren,insertRename,Term.relabel_relabel] using produced

private theorem consRow (L path : Program 3) (types : List Nat)
    (current seed tail ctx added removed removedKeys H : OTerm α)
    (cell : D B Γ (consGraph current seed tail))
    (prior : D B Γ (listRow L path types tail ctx added removed H))
    (pool : D B Γ (unary parser (suc removedKeys) removed))
    (prove : PhysicalInsertRowsInScope B Γ L path types ctx added removedKeys H) :
    D B Γ (listRow L path types current ctx added removed H) := by
  apply listIntro
  intro β j Δ out keep
  let a := current.relabel j
  let c := ctx.relabel j
  let orig := added.relabel j
  let M := programGraph (addressSlots L types) out ![a,c]
  let P := subsetAt a orig
  let Ω := P :: M :: Δ
  have c' := renameInto cell j Δ keep
  rw [consGraphRename] at c'
  have prev := renameInto prior j Δ keep
  rw [listRename] at prev
  have observed := renameInto pool j Δ keep
  rw [unaryRename,sucRelabel] at observed
  have retained (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ Ω :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keep p hp))
  change D B Δ (M.imp (P.imp (StatInsertList path a out (removed.relabel j) (H.relabel j))))
  apply impI
  apply impI
  exact fromCurrentCons L path types a (seed.relabel j) (tail.relabel j) c orig
    (removed.relabel j) (removedKeys.relabel j) (H.relabel j) out (wk (wk c')) (wk (wk prev))
    hyp (wk hyp) (wk (wk observed)) (moveProvider L path types ctx added removedKeys H j Ω retained prove)

set_option maxHeartbeats 1250000 in
theorem exact_OpenConstructedStatInsertList : OpenConstructedStatInsertList := by
  intro L path types B α Γ ctx added mapped removed removedKeys H prove pool actual
  let theta := motive L path types ctx added removed H
  have base : D B Γ (atCode theta z) := by
    rw [motiveCode]
    exact baseRow L path types ctx added removed H
  have step : D B Γ (constructors theta) := by
    apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody theta)
    let j : α → α ⊕ Fin 3 := Sum.inl
    let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
    let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
    let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
    let C := consGraph n d t
    let R := listRow L path types t (ctx.relabel j) (added.relabel j) (removed.relabel j) (H.relabel j)
    let G := Γ.map (fun p => p.relabel j)
    let Ω := R :: C :: G
    have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ Ω :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    have seen := renameInto pool j Ω retain
    rw [unaryRename,sucRelabel] at seen
    change D B G (C.imp ((atIndex theta 2).imp (atIndex theta 0)))
    simp only [theta,motiveIndex]
    apply impI
    apply impI
    exact consRow L path types n d t (ctx.relabel j) (added.relabel j) (removed.relabel j) (removedKeys.relabel j)
      (H.relabel j) (wk hyp) hyp seen (moveProvider L path types ctx added removedKeys H j Ω retain prove)
  have all := actualOriginalListInductionAtCode B α Γ theta added (andI base step)
  rw [motiveCode] at all
  exact mp (mp (listUse L path types added ctx added removed H mapped all) actual) (subsetId added)

#print axioms exact_OpenConstructedStatInsertList

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListProofV1
