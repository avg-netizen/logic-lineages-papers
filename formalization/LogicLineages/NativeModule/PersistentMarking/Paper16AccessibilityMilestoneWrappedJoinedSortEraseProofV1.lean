module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortAdjacentSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortCommutationStatementChecks

/-! Frozen targets SHA-256 `472fcbc5f124c92054829e4ff2072789ba559966c317aca8ae5d14969df37210`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (equalEqn headTransport valueUnique)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindEmbedding sucSubst zSubst varBind eqn eqnSubst eqnRelabel)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph1 graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph1Rename graph2Rename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort insert)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortAdjacentSupportProof
  (unaryCases sortConsRecover)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortValueProof (sortCons)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortCommutationStatementChecks
  (insertCommutation)
open ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof
  (binaryCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
  (exact_ScratchEraseCases scratchEraseHitRename)
open Paper16AccessibilityMilestoneWrappedJoinedSortEraseTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem eraseClauseSubst {β : Type}
    (raw needle code rest whole reduced rebuilt : OTerm α) (ts : α → OTerm β) :
    (eraseSortClause raw needle code rest whole reduced rebuilt).subst (fun a => emb (ts a)) =
      eraseSortClause (raw.subst ts) (needle.subst ts) (code.subst ts) (rest.subst ts)
        (whole.subst ts) (reduced.subst ts) (rebuilt.subst ts) := by
  simp only [eraseSortClause,eraseSortReports,scratchEraseHit,impSubst,conjunctionSubst,
    graph1,graph2,programSubst,consTermSubst,emptySubst,sucSubst,zSubst,eqnSubst]

private theorem eraseAtSubst {β : Type} (raw : OTerm α) (ts : α → OTerm β) :
    (eraseSortAt raw).subst (fun a => emb (ts a)) = eraseSortAt (raw.subst ts) := by
  unfold eraseSortAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [eraseSortMatrix,eraseClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem eraseAtRename {β : Type} (raw : OTerm α) (j : α → β) :
    (eraseSortAt raw).relabel j = eraseSortAt (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (eraseSortAt raw).subst (fun a => emb (.var (j a))) = _
  rw [eraseAtSubst]
  simp only [← termRelabelAsSubst]

private theorem eraseBelowRename {β : Type} (raw : OTerm α) (j : α → β) :
    (eraseSortBelow raw).relabel j = eraseSortBelow (raw.relabel j) := by
  unfold eraseSortBelow
  rw [belowRename]
  unfold eraseSortPredicate
  rw [eraseAtRename]
  rfl

private theorem eraseInstantiate (raw : OTerm α) :
    instantiate eraseSortPredicate (emb raw) = eraseSortAt raw := by
  rw [eraseSortPredicate,instantiate,bindEmbedding,eraseAtSubst]
  simp only [varBind]

private theorem eraseLift :
    lift (eraseSortPredicate (α := α)) = eraseSortPredicate (α := α ⊕ Fin 1) := by
  unfold lift eraseSortPredicate
  rw [eraseAtRename]
  rfl

private theorem eraseWitness (raw : OTerm α) (v : Fin 6 → OTerm α) :
    (eraseSortMatrix raw).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      eraseSortClause raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [eraseSortMatrix,eraseClauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atUse (raw : OTerm α) (v : Fin 6 → OTerm α) (held : D B Γ (eraseSortAt raw)) :
    D B Γ (eraseSortClause raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  obtain ⟨d⟩ := elimination B α 6 Γ (eraseSortMatrix raw) (fun i => emb (v i)) held
  rw [eraseWitness] at d
  exact ⟨d⟩

private theorem atEarlier (raw child : OTerm α) (earlier : D B Γ (eraseSortBelow raw))
    (small : D B Γ (ltF child raw)) : D B Γ (eraseSortAt child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := small
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp eraseSortPredicate) (emb child)) at point
  rw [belowElimSyntax,eraseInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

private theorem eraseAtUse (raw needle code rest whole reduced rebuilt : OTerm α)
    (law : D B Γ (eraseSortAt raw)) (tokens : D B Γ (eraseSortReports raw needle code rest whole reduced rebuilt)) :
    D B Γ (eqn whole rebuilt) := by
  obtain ⟨rule⟩ := atUse raw ![needle,code,rest,whole,reduced,rebuilt] law
  obtain ⟨active⟩ := tokens
  exact ⟨Derivation.implicationElimination rule active⟩

private theorem commuteResults (sorted needle head firstNeedle firstHead whole rebuilt : OTerm α)
    (a : D B Γ (graph2 insert firstNeedle sorted needle))
    (b : D B Γ (graph2 insert whole firstNeedle head))
    (c : D B Γ (graph2 insert firstHead sorted head))
    (d : D B Γ (graph2 insert rebuilt firstHead needle)) :
    D B Γ (eqn whole rebuilt) := by
  obtain ⟨law⟩ := insertCommutation B α sorted needle head firstNeedle firstHead whole rebuilt
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := d
  simpa only [equalEqn] using Nonempty.intro
    (Derivation.implicationElimination (Derivation.weakening (by simp : ∀ f ∈ [], f ∈ Γ) law)
      (.conjunctionIntroduction a (.conjunctionIntroduction b (.conjunctionIntroduction c d))))

private theorem transportInsertState (previous current head out : OTerm α)
    (same : D B Γ (eqn previous current))
    (held : D B Γ (graph2 insert out previous head)) :
    D B Γ (graph2 insert out current head) :=
  headTransport insert out previous current (Fin.cons head Fin.elim0) same held

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ}
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (stay : ∀ f ∈ Δ, f.relabel k ∈ Θ) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
  intro f hit
  simpa only [formulaRelabelComposition] using stay (f.relabel j) (keep f hit)

set_option maxHeartbeats 700000 in
private theorem eraseBelowHead (raw needle rest whole reduced rebuilt head tail subCode subRest : OTerm α)
    (first : D B Γ (consGraph raw head tail)) (second : D B Γ (consGraph rest head subRest))
    (hit : D B Γ (scratchEraseHit tail needle subCode subRest))
    (law : D B Γ (eraseSortAt tail))
    (wholeRun : D B Γ (graph1 sort whole raw)) (reducedRun : D B Γ (graph1 sort reduced rest))
    (rebuiltRun : D B Γ (graph2 insert rebuilt reduced needle)) :
    D B Γ (eqn whole rebuilt) := by
  apply unaryCases sort tail (eqn whole rebuilt)
  intro β j Δ sortedTail keep tailRun
  rw [eqnRelabel]
  apply unaryCases sort (subRest.relabel j) (eqn (whole.relabel j) (rebuilt.relabel j))
  intro γ k Θ sortedSub stay subRun
  rw [eqnRelabel]
  apply binaryCases insert sortedSub ((needle.relabel j).relabel k) _
  intro δ l Ξ middle retain middleRun
  rw [eqnRelabel]
  let ren := l ∘ (k ∘ j)
  have still := keepTwo (keepTwo keep stay) retain
  have tailRun' := renameInto tailRun (l ∘ k) Ξ (keepTwo stay retain)
  have subRun' := renameInto subRun l Ξ retain
  have first' := renameInto first ren Ξ still
  have second' := renameInto second ren Ξ still
  have hit' := renameInto hit ren Ξ still
  have law' := renameInto law ren Ξ still
  have wholeRun' := renameInto wholeRun ren Ξ still
  have reducedRun' := renameInto reducedRun ren Ξ still
  have rebuiltRun' := renameInto rebuiltRun ren Ξ still
  simp only [graph1Rename,Term.relabel_relabel] at tailRun' subRun' wholeRun' reducedRun'
  simp only [consGraphRename] at first' second'
  rw [scratchEraseHitRename] at hit'
  rw [eraseAtRename] at law'
  rw [graph2Rename] at rebuiltRun'
  let sTail := (sortedTail.relabel k).relabel l
  let sSub := sortedSub.relabel l
  let a := raw.relabel ren
  let b := rest.relabel ren
  let t := tail.relabel ren
  let u := subRest.relabel ren
  let n := needle.relabel ren
  let h := head.relabel ren
  let before := whole.relabel ren
  let after := reduced.relabel ren
  let repaired := rebuilt.relabel ren
  have tailGraph : D B Ξ (graph1 sort sTail t) := by
    simpa only [sTail,t,ren,Term.relabel_relabel,Function.comp_assoc] using tailRun'
  have subGraph : D B Ξ (graph1 sort sSub u) := by
    simpa only [sSub,u,ren,Term.relabel_relabel] using subRun'
  have mGraph : D B Ξ (graph2 insert middle sSub n) := by
    simpa only [sSub,n,ren,Term.relabel_relabel] using middleRun
  obtain ⟨h1⟩ := hit'
  obtain ⟨h2⟩ := tailGraph
  obtain ⟨h3⟩ := subGraph
  obtain ⟨h4⟩ := mGraph
  have same := eraseAtUse t n (subCode.relabel ren) u sTail sSub middle law'
    ⟨.conjunctionIntroduction h1 (.conjunctionIntroduction h2 (.conjunctionIntroduction h3 h4))⟩
  have insertBefore := sortConsRecover a h t sTail before first' ⟨h2⟩ wholeRun'
  have insertAfter := sortConsRecover b h u sSub after second' ⟨h3⟩ reducedRun'
  have viaErase := transportInsertState sTail middle h before same insertBefore
  have equal := commuteResults sSub n h middle after before repaired ⟨h4⟩ viaErase insertAfter rebuiltRun'
  simpa only [before,repaired,ren,Term.relabel_relabel] using equal

set_option maxHeartbeats 600000 in
private theorem eraseStep (raw : OTerm α) (lower : D B Γ (eraseSortBelow raw)) : D B Γ (eraseSortAt raw) := by
  let β := α ⊕ Fin 6
  let Δ := Γ.map (fun f => f.relabel (Sum.inl : α → β))
  let r := raw.relabel (Sum.inl : α → β)
  let v : Fin 6 → OTerm β := fun i => .var (.inr i)
  let claim := eraseSortReports r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  let Θ := claim :: Δ
  have keep : ∀ f ∈ Γ, f.relabel (Sum.inl : α → β) ∈ Θ :=
    fun f found => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,found,rfl⟩)
  have below := renameInto lower (Sum.inl : α → β) Θ keep
  rw [eraseBelowRename] at below
  have active : Derivation B Θ claim := .hypothesis List.mem_cons_self
  have run : D B Θ (graph1 sort (v 3) r) := ⟨.conjunctionLeft (.conjunctionRight active)⟩
  have rest : D B Θ (graph1 sort (v 4) (v 2)) :=
    ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight active))⟩
  have rebuilt : D B Θ (graph2 insert (v 5) (v 4) (v 0)) :=
    ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight active))⟩
  let goal := eqn (v 3) (v 5)
  have closed : D B Θ goal := by
    apply exact_ScratchEraseCases B β Θ r (v 0) (v 1) (v 2) goal ⟨.conjunctionLeft active⟩
    · intro γ j Ξ stay cell
      have run' := renameInto run j Ξ stay
      have rest' := renameInto rest j Ξ stay
      have rebuilt' := renameInto rebuilt j Ξ stay
      simp only [graph1Rename] at run' rest'
      rw [graph2Rename] at rebuilt'
      change D B Ξ ((eqn (v 3) (v 5)).relabel j)
      rw [eqnRelabel]
      have expected := sortCons (r.relabel j) ((v 0).relabel j) ((v 2).relabel j)
        ((v 4).relabel j) ((v 5).relabel j) cell rest' rebuilt'
      exact valueUnique sort ((v 3).relabel j) ((v 5).relabel j)
        (Fin.cons (r.relabel j) Fin.elim0) run' expected
    · intro γ j Ξ head tail subCode subRest stay first second hit
      have below' := renameInto below j Ξ stay
      rw [eraseBelowRename] at below'
      have law := atEarlier (r.relabel j) tail below' (consTailDescent (r.relabel j) head tail first)
      have run' := renameInto run j Ξ stay
      have rest' := renameInto rest j Ξ stay
      have rebuilt' := renameInto rebuilt j Ξ stay
      simp only [graph1Rename] at run' rest'
      rw [graph2Rename] at rebuilt'
      change D B Ξ ((eqn (v 3) (v 5)).relabel j)
      rw [eqnRelabel]
      exact eraseBelowHead (r.relabel j) ((v 0).relabel j) ((v 2).relabel j)
        ((v 3).relabel j) ((v 4).relabel j) ((v 5).relabel j)
        head tail subCode subRest first second hit law run' rest' rebuilt'
  obtain ⟨proof⟩ := closed
  exact introduction B α 6 Γ (eraseSortMatrix raw) ⟨Derivation.implicationIntroduction proof⟩

theorem exact_SortAfterSuccessfulScratchErase : SortAfterSuccessfulScratchErase := by
  intro B α Γ raw needle code rest whole reduced rebuilt tokens
  let θ : Formula (α ⊕ Fin 1) := eraseSortPredicate
  have step : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B (below (lift (eraseSortPredicate (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (eraseSortAt (.var (.inr 0)))
    rw [eraseLift]
    exact eraseStep (α := α ⊕ Fin 1) (.var (Sum.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction θ step
  have result := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate eraseSortPredicate (emb raw)) at result
  rw [eraseInstantiate] at result
  exact eraseAtUse raw needle code rest whole reduced rebuilt ⟨result⟩ tokens

#print axioms exact_SortAfterSuccessfulScratchErase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseProofV1
