module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen targets SHA-256 `e5e14b184aaa3f8bee8a1e4efa0ef1bb6e9f4aab674cb756575cdcd3468e68ae`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename valueUnique)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindEmbedding suc z sucSubst zSubst varBind sucRelabel zRelabel)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename graph3Rename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalRawListRecursionProof (consValue)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof
  (exact_LiteralEquivalenceReflexive exact_LiteralObserverTransitivity)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots prependSlot)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1 (exact_OpenAddressSlotsCons)
open Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetProofV1
  (exact_PrependSlotPreservesPermutation exact_TwoPrependSlotsCommuteUpToPermutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
  (exact_ScratchEraseCases scratchEraseHitRename)
open Paper16AccessibilityMilestoneWrappedJoinedAddressEraseTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

variable {L : Program 3} {types : List Nat}

private theorem binaryTape (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem tripleTape (a b c : OTerm α) :
    (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) : Fin 3 → OTerm α) = ![a,b,c] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem eraseClauseSubst {β : Type}
    (raw ctx needle code rest whole reduced rebuilt : OTerm α) (ts : α → OTerm β) :
    (addressEraseClause L types raw ctx needle code rest whole reduced rebuilt).subst (fun a => emb (ts a)) =
      addressEraseClause L types (raw.subst ts) (ctx.subst ts) (needle.subst ts) (code.subst ts) (rest.subst ts)
        (whole.subst ts) (reduced.subst ts) (rebuilt.subst ts) := by
  simp only [addressEraseClause,addressEraseReports,scratchEraseHit,impSubst,conjunctionSubst,
    graph2,graph3,programSubst,consTermSubst,emptySubst,sucSubst,zSubst]

private theorem eraseAtSubst {β : Type} (raw : OTerm α) (ts : α → OTerm β) :
    (addressEraseAt L types raw).subst (fun a => emb (ts a)) = addressEraseAt L types (raw.subst ts) := by
  unfold addressEraseAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [addressEraseMatrix,eraseClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem eraseAtRename {β : Type} (raw : OTerm α) (j : α → β) :
    (addressEraseAt L types raw).relabel j = addressEraseAt L types (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (addressEraseAt L types raw).subst (fun a => emb (.var (j a))) = _
  rw [eraseAtSubst]
  simp only [← termRelabelAsSubst]

private theorem eraseBelowRename {β : Type} (raw : OTerm α) (j : α → β) :
    (addressEraseBelow L types raw).relabel j = addressEraseBelow L types (raw.relabel j) := by
  unfold addressEraseBelow
  rw [belowRename]
  unfold addressErasePredicate
  rw [eraseAtRename]
  rfl

private theorem eraseInstantiate (raw : OTerm α) :
    instantiate (addressErasePredicate L types) (emb raw) = addressEraseAt L types raw := by
  rw [addressErasePredicate,instantiate,bindEmbedding,eraseAtSubst]
  simp only [varBind]

private theorem eraseLift :
    lift (addressErasePredicate (α := α) L types) = addressErasePredicate (α := α ⊕ Fin 1) L types := by
  unfold lift addressErasePredicate
  rw [eraseAtRename]
  rfl

private theorem eraseWitness (raw : OTerm α) (v : Fin 7 → OTerm α) :
    (addressEraseMatrix L types raw).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      addressEraseClause L types raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [addressEraseMatrix,eraseClauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atUse (raw : OTerm α) (v : Fin 7 → OTerm α) (held : D B Γ (addressEraseAt L types raw)) :
    D B Γ (addressEraseClause L types raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  obtain ⟨d⟩ := elimination B α 7 Γ (addressEraseMatrix L types raw) (fun i => emb (v i)) held
  rw [eraseWitness] at d
  exact ⟨d⟩

private theorem atEarlier (raw child : OTerm α) (earlier : D B Γ (addressEraseBelow L types raw))
    (small : D B Γ (ltF child raw)) : D B Γ (addressEraseAt L types child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := small
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (addressErasePredicate L types)) (emb child)) at point
  rw [belowElimSyntax,eraseInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

private theorem eraseAtUse (raw ctx needle code rest whole reduced rebuilt : OTerm α)
    (law : D B Γ (addressEraseAt L types raw)) (tokens : D B Γ (addressEraseReports L types raw ctx needle code rest whole reduced rebuilt)) :
    D B Γ (graph2 permutation (suc z) whole rebuilt) := by
  obtain ⟨rule⟩ := atUse raw ![ctx,needle,code,rest,whole,reduced,rebuilt] law
  obtain ⟨active⟩ := tokens
  exact ⟨Derivation.implicationElimination rule active⟩

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ}
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (stay : ∀ f ∈ Δ, f.relabel k ∈ Θ) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
  intro f hit
  simpa only [formulaRelabelComposition] using stay (f.relabel j) (keep f hit)

private theorem addressEraseHead (raw ctx needle rest whole reduced rebuilt : OTerm α)
    (cell : D B Γ (consGraph raw needle rest))
    (mapped : D B Γ (graph2 (addressSlots L types) whole raw ctx))
    (sub : D B Γ (graph2 (addressSlots L types) reduced rest ctx))
    (prep : D B Γ (graph3 (prependSlot L types) rebuilt needle reduced ctx)) :
    D B Γ (graph2 permutation (suc z) whole rebuilt) := by
  have expected := consValue (constantZero 1) (prependSlot L types)
    raw needle rest reduced rebuilt ![ctx] cell sub prep
  have same := valueUnique (addressSlots L types) rebuilt whole ![raw,ctx] expected mapped
  exact headTransport permutation (suc z) rebuilt whole ![rebuilt] same
    (exact_LiteralEquivalenceReflexive B α Γ rebuilt)

set_option maxHeartbeats 660000 in
private theorem combineTail (ctx head needle tail code subRest whole reduced rebuilt mappedTail mappedSubRest : OTerm α)
    (state : D B Γ (scratchEraseHit tail needle code subRest))
    (law : D B Γ (addressEraseAt L types tail))
    (onTail : D B Γ (graph2 (addressSlots L types) mappedTail tail ctx))
    (onRest : D B Γ (graph2 (addressSlots L types) mappedSubRest subRest ctx))
    (onWhole : D B Γ (graph3 (prependSlot L types) whole head mappedTail ctx))
    (onReduced : D B Γ (graph3 (prependSlot L types) reduced head mappedSubRest ctx))
    (onRebuilt : D B Γ (graph3 (prependSlot L types) rebuilt needle reduced ctx)) :
    D B Γ (graph2 permutation (suc z) whole rebuilt) := by
  let P := prependSlot L types
  let goal := graph2 permutation (suc z) whole rebuilt
  apply programCases P ![needle,mappedSubRest,ctx] goal
  intro β j Δ middle keep viaNeedle
  rw [tripleInputsRename] at viaNeedle
  simp only [goal,graph2Rename,sucRelabel,zRelabel]
  apply programCases P ![head.relabel j,middle,ctx.relabel j] _
  intro γ k Θ join stay viaHead
  rw [tripleInputsRename] at viaHead
  simp only [graph2Rename,sucRelabel,zRelabel]
  let ren := k ∘ j
  have all := keepTwo keep stay
  have earlier := renameInto law ren Θ all
  rw [eraseAtRename] at earlier
  have hit := renameInto state ren Θ all
  rw [scratchEraseHitRename] at hit
  have lt := renameInto onTail ren Θ all
  have lr := renameInto onRest ren Θ all
  have x := renameInto onWhole ren Θ all
  have y := renameInto onReduced ren Θ all
  have e := renameInto onRebuilt ren Θ all
  have n := renameInto viaNeedle k Θ stay
  simp only [graph2Rename] at lt lr
  simp only [graph3Rename] at x y e
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at n
  let c := ctx.relabel ren
  let a := head.relabel ren
  let b := needle.relabel ren
  let t := mappedTail.relabel ren
  let u := mappedSubRest.relabel ren
  let l := whole.relabel ren
  let r := reduced.relabel ren
  let out := rebuilt.relabel ren
  let m := middle.relabel k
  have insertion : D B Θ (graph3 P m b u c) := by
    simpa only [graph3,tripleTape,m,b,u,c,ren] using n
  obtain ⟨h₁⟩ := hit
  obtain ⟨h₂⟩ := lt
  obtain ⟨h₃⟩ := lr
  obtain ⟨h₄⟩ := insertion
  have fromTail := eraseAtUse (tail.relabel ren) c b (code.relabel ren) (subRest.relabel ren) t u m
    earlier ⟨.conjunctionIntroduction h₁ (.conjunctionIntroduction h₂ (.conjunctionIntroduction h₃ h₄))⟩
  have headInsert : D B Θ (graph3 P join a m c) := by
    simpa only [graph3,tripleTape,a,c,m,ren,Term.relabel_relabel] using viaHead
  have same := exact_PrependSlotPreservesPermutation L types B γ Θ a c t m l join fromTail x headInsert
  have swap := exact_TwoPrependSlotsCommuteUpToPermutation L types B γ Θ a b c u r m join out
    y ⟨h₄⟩ headInsert e
  have result := exact_LiteralObserverTransitivity l join out same swap
  simpa only [graph2,binaryTape,l,out,ren,Term.relabel_relabel] using result

set_option maxHeartbeats 700000 in
private theorem addressEraseTail (raw ctx needle rest whole reduced rebuilt head tail subCode subRest : OTerm α)
    (first : D B Γ (consGraph raw head tail)) (second : D B Γ (consGraph rest head subRest))
    (hit : D B Γ (scratchEraseHit tail needle subCode subRest))
    (law : D B Γ (addressEraseAt L types tail))
    (wholeMap : D B Γ (graph2 (addressSlots L types) whole raw ctx))
    (reducedMap : D B Γ (graph2 (addressSlots L types) reduced rest ctx))
    (rebuiltMap : D B Γ (graph3 (prependSlot L types) rebuilt needle reduced ctx)) :
    D B Γ (graph2 permutation (suc z) whole rebuilt) := by
  let goal := graph2 permutation (suc z) whole rebuilt
  apply exact_OpenAddressSlotsCons L types B α Γ raw head tail ctx whole goal first wholeMap
  intro β j Δ mappedTail keep firstMap firstStep
  have second' := renameInto second j Δ keep
  have reduced' := renameInto reducedMap j Δ keep
  rw [consGraphRename] at second'
  rw [graph2Rename] at reduced'
  apply exact_OpenAddressSlotsCons L types B β Δ (rest.relabel j) (head.relabel j) (subRest.relabel j)
    (ctx.relabel j) (reduced.relabel j) (goal.relabel j) second' reduced'
  intro γ k Θ mappedRest stay secondMap secondStep
  let ren := k ∘ j
  have all := keepTwo keep stay
  have law' := renameInto law ren Θ all
  have hit' := renameInto hit ren Θ all
  have rebuild := renameInto rebuiltMap ren Θ all
  have mapTail := renameInto firstMap k Θ stay
  have stepTail := renameInto firstStep k Θ stay
  rw [eraseAtRename] at law'
  rw [scratchEraseHitRename] at hit'
  rw [graph3Rename] at rebuild
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at mapTail
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at stepTail
  have repair := combineTail (ctx.relabel ren) (head.relabel ren) (needle.relabel ren)
    (tail.relabel ren) (subCode.relabel ren) (subRest.relabel ren) (whole.relabel ren)
    (reduced.relabel ren) (rebuilt.relabel ren) (mappedTail.relabel k) mappedRest
    hit' law' (by simpa only [graph2,binaryTape,ren] using mapTail)
    (by simpa only [graph2,binaryTape,ren,Term.relabel_relabel] using secondMap)
    (by simpa only [graph3,tripleTape,ren] using stepTail)
    (by simpa only [graph3,tripleTape,ren,Term.relabel_relabel] using secondStep) rebuild
  simpa only [goal,graph2Rename,sucRelabel,zRelabel,ren,Term.relabel_relabel] using repair

set_option maxHeartbeats 600000 in
private theorem eraseStep (raw : OTerm α) (lower : D B Γ (addressEraseBelow L types raw)) :
    D B Γ (addressEraseAt L types raw) := by
  let β := α ⊕ Fin 7
  let Δ := Γ.map (fun f => f.relabel (Sum.inl : α → β))
  let r := raw.relabel (Sum.inl : α → β)
  let v : Fin 7 → OTerm β := fun i => .var (.inr i)
  let claim := addressEraseReports L types r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  let Θ := claim :: Δ
  have keep : ∀ f ∈ Γ, f.relabel (Sum.inl : α → β) ∈ Θ :=
    fun f found => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,found,rfl⟩)
  have below := renameInto lower (Sum.inl : α → β) Θ keep
  rw [eraseBelowRename] at below
  have active : Derivation B Θ claim := .hypothesis List.mem_cons_self
  have run : D B Θ (graph2 (addressSlots L types) (v 4) r (v 0)) :=
    ⟨.conjunctionLeft (.conjunctionRight active)⟩
  have rest : D B Θ (graph2 (addressSlots L types) (v 5) (v 3) (v 0)) :=
    ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight active))⟩
  have rebuilt : D B Θ (graph3 (prependSlot L types) (v 6) (v 1) (v 5) (v 0)) :=
    ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight active))⟩
  let goal := graph2 permutation (suc z) (v 4) (v 6)
  have closed : D B Θ goal := by
    apply exact_ScratchEraseCases B β Θ r (v 1) (v 2) (v 3) goal ⟨.conjunctionLeft active⟩
    · intro γ j Ξ stay cell
      have run' := renameInto run j Ξ stay
      have rest' := renameInto rest j Ξ stay
      have rebuilt' := renameInto rebuilt j Ξ stay
      simp only [graph2Rename] at run' rest'
      rw [graph3Rename] at rebuilt'
      change D B Ξ ((graph2 permutation (suc z) (v 4) (v 6)).relabel j)
      simp only [graph2Rename,sucRelabel,zRelabel]
      exact addressEraseHead (r.relabel j) ((v 0).relabel j) ((v 1).relabel j) ((v 3).relabel j)
        ((v 4).relabel j) ((v 5).relabel j) ((v 6).relabel j) cell run' rest' rebuilt'
    · intro γ j Ξ head tail subCode subRest stay first second hit
      have below' := renameInto below j Ξ stay
      rw [eraseBelowRename] at below'
      have law := atEarlier (r.relabel j) tail below' (consTailDescent (r.relabel j) head tail first)
      have run' := renameInto run j Ξ stay
      have rest' := renameInto rest j Ξ stay
      have rebuilt' := renameInto rebuilt j Ξ stay
      simp only [graph2Rename] at run' rest'
      rw [graph3Rename] at rebuilt'
      change D B Ξ ((graph2 permutation (suc z) (v 4) (v 6)).relabel j)
      simp only [graph2Rename,sucRelabel,zRelabel]
      exact addressEraseTail (r.relabel j) ((v 0).relabel j) ((v 1).relabel j) ((v 3).relabel j)
        ((v 4).relabel j) ((v 5).relabel j) ((v 6).relabel j)
        head tail subCode subRest first second hit law run' rest' rebuilt'
  obtain ⟨proof⟩ := closed
  exact introduction B α 7 Γ (addressEraseMatrix L types raw) ⟨Derivation.implicationIntroduction proof⟩

theorem exact_AddressSlotsMovesErase : AddressSlotsMovesErase := by
  intro L types B α Γ raw ctx needle code rest whole reduced rebuilt tokens
  let θ : Formula (α ⊕ Fin 1) := addressErasePredicate L types
  have step : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B (below (lift (addressErasePredicate (α := α) L types)) (.var (.inr 0)) :: Γ.map weaken)
      (addressEraseAt L types (.var (.inr 0)))
    rw [eraseLift]
    exact eraseStep (α := α ⊕ Fin 1) (.var (Sum.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction θ step
  have result := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (addressErasePredicate L types) (emb raw)) at result
  rw [eraseInstantiate] at result
  exact eraseAtUse raw ctx needle code rest whole reduced rebuilt ⟨result⟩ tokens

#print axioms exact_AddressSlotsMovesErase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseProofV1
