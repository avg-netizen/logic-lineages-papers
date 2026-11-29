module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenForwardProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBackwardProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonNilProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGateProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveChosenConsChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveDeadCurrentChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionFinishSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveTransitivityGapProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionFinishProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveTerminalityGapProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (allEmbeddedSubst liftTermSubst programSubst)
open ID1Completion.InternalControlGraphSupportProof (outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (z suc emb sucSubst sucRelabel zRelabel bindEmbedding liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget targetGate)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (reportsCases supply)
open NumberedWindowInternalSparseAddressPositiveOpenTapeProof (acceptedRename)
open NumberedWindowInternalSparseAddressSingletonNilProof (finishNil)
open NumberedWindowInternalSparseFieldInductionTargets
open NumberedWindowInternalSparseFieldInductionProof (atTerm)
open NumberedWindowInternalSparseFieldExistentialProof (consGraphRename)
open NumberedWindowInternalSparsePathAdvance (advance)
open NumberedWindowInternalSparsePathAdvanceTargets (selectedGraph)
open NumberedWindowInternalSparsePathAdvanceOpenSyntaxProof (coords coordsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceChecks (exact_OpenSuccessfulAdvanceCalls)
open NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof (reportCases)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGateProof (acceptCalls)
open NumberedWindowInternalSparsePathSuccessfulAdvanceSyntaxProof (acceptsRename)
open NumberedWindowInternalSparsePositiveChosenConsChecks (exact_OpenFinishCons)
open NumberedWindowInternalSparsePositiveChosenConsTargets (genuineHead)
open NumberedWindowInternalSparsePositiveDeadCurrentChecks (exact_OpenNoCurrentFinishZero)
open NumberedWindowInternalSparsePositiveFold (finish)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (finishAt positiveAt)
open NumberedWindowInternalSparsePositiveHeadDecompositionFinishSyntaxProof (finishAtRename)
open NumberedWindowInternalSparsePositiveHeadDecompositionFinishProof (fromPositive toPositive)
open NumberedWindowInternalSparsePositiveOutputTargets (args4)
open NumberedWindowInternalSparsePositiveTerminalityGapProof (gapRename)
open NumberedWindowInternalSparsePositiveTransitivityGapProof (badFinish)
open Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp impI mp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem finishSubst (raw : Program 5) (L : Program 3)
    (ctx ty start cert target : OTerm α) (σ : α → OTerm β) :
    (finishAt raw L ctx ty start cert target).subst (fun a => emb (σ a)) =
      finishAt raw L (ctx.subst σ) (ty.subst σ) (start.subst σ) (cert.subst σ) (target.subst σ) := by
  unfold finishAt
  rw [programSubst,sucSubst]
  congr 1
  funext k
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases (sucSubst start σ)
    (Fin.cases rfl (fun i => Fin.elim0 i)))) k

private theorem rowSubst (p q : Program 5) (L : Program 3)
    (ctx ty start cert target : OTerm α) (σ : α → OTerm β) :
    (finishRow p q L ctx ty start cert target).subst (fun a => emb (σ a)) =
      finishRow p q L (ctx.subst σ) (ty.subst σ) (start.subst σ) (cert.subst σ)
        (target.subst σ) := by
  simp only [finishRow,impSubst,finishSubst]

private theorem eachSubst (p q : Program 5) (L : Program 3)
    (ctx ty cert target : OTerm α) (σ : α → OTerm β) :
    (eachStart p q L ctx ty cert target).subst (fun a => emb (σ a)) =
      eachStart p q L (ctx.subst σ) (ty.subst σ) (cert.subst σ) (target.subst σ) := by
  simp only [eachStart,eachStartBody,allEmbeddedSubst,rowSubst,liftTermSubst] <;> rfl

private theorem eachRename (p q : Program 5) (L : Program 3)
    (ctx ty cert target : OTerm α) (j : α → β) :
    (eachStart p q L ctx ty cert target).relabel j =
      eachStart p q L (ctx.relabel j) (ty.relabel j) (cert.relabel j) (target.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (eachStart p q L ctx ty cert target).subst (fun a => emb (.var (j a))) = _
  simp only [eachSubst,← termRelabelAsSubst]

private theorem startAt (p q : Program 5) (L : Program 3)
    (ctx ty start cert target : OTerm α) :
    instantiate (eachStartBody p q L ctx ty cert target) (emb start) =
      finishRow p q L ctx ty start cert target := by
  rw [eachStartBody,instantiate,bindEmbedding,rowSubst]
  simp only [liftBind,varBind]

private theorem atStart (p q : Program 5) (L : Program 3) (ctx ty start cert target : OTerm α)
    (h : D B Γ (eachStart p q L ctx ty cert target)) :
    D B Γ (finishRow p q L ctx ty start cert target) := by
  obtain ⟨d⟩ := h
  have got := Derivation.universalElimination (emb start) d
  rw [startAt] at got
  exact ⟨got⟩

private theorem motiveCode (p q : Program 5) (L : Program 3) (ctx ty cert target : OTerm α) :
    atCode (finishMotive p q L ctx ty target) cert = eachStart p q L ctx ty cert target := by
  rw [atCode,instantiate,bindEmbedding,finishMotive,eachSubst]
  simp only [liftBind,varBind]

private theorem motiveIndex (p q : Program 5) (L : Program 3) (ctx ty target : OTerm α) (index : Fin 3) :
    atIndex (finishMotive p q L ctx ty target) index =
      eachStart p q L (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (.var (.inr index)) (target.relabel Sum.inl) := by
  rw [atIndex,finishMotive,eachRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

private theorem uniformStart (p q : Program 5) (L : Program 3) (ctx ty cert target : OTerm α)
    (complete : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (start : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (finishAt p L (ctx.relabel j) (ty.relabel j) start (cert.relabel j) (target.relabel j)) →
      D B Δ (finishAt q L (ctx.relabel j) (ty.relabel j) start (cert.relabel j) (target.relabel j))) :
    D B Γ (eachStart p q L ctx ty cert target) := by
  let j : α → α ⊕ Fin 1 := Sum.inl
  let v : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let P := finishAt p L (ctx.relabel j) (ty.relabel j) v (cert.relabel j) (target.relabel j)
  let Δ := P :: Γ.map weaken
  have keep (f : Formula α) (h : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  obtain ⟨done⟩ := complete _ j Δ v keep hyp
  exact ⟨Derivation.universalIntroduction (Derivation.implicationIntroduction done)⟩

private theorem moveAdvance (p q : Program 5) (L : Program 3) (replay : OpenRawImplication p q)
    (ctx ty start h next : OTerm α)
    (report : D B Γ (selectedGraph p L (suc next) ctx ty (suc start) h)) :
    D B Γ (selectedGraph q L (suc next) ctx ty (suc start) h) := by
  have found := closedApply (andL (exact_OpenSuccessfulAdvanceCalls B p L α ctx ty start h next)) report
  apply reportCases p L ctx ty start h next (selectedGraph q L (suc next) ctx ty (suc start) h) found
  intro β j Δ s token t _ facts
  rw [acceptsRename]
  have lifted := replay B β Δ ![ctx.relabel j,ty.relabel j,s,token,t] (andL (andR facts))
  exact acceptCalls q L (ctx.relabel j) (ty.relabel j) (start.relabel j) (h.relabel j)
    (next.relabel j) s token t (andI (andL facts) (andI lifted (andR (andR facts))))

private theorem replayCons (p q : Program 5) (L : Program 3) (replay : OpenRawImplication p q)
    (ctx ty cert target hd tl : OTerm α) (cell : D B Γ (consGraph cert hd tl))
    (prior : D B Γ (eachStart p q L ctx ty tl target)) : D B Γ (eachStart p q L ctx ty cert target) := by
  apply uniformStart
  intro β j Δ start keep oldFinish
  let c := ctx.relabel j
  let t := ty.relabel j
  let m := target.relabel j
  let w := cert.relabel j
  let h := hd.relabel j
  let tail := tl.relabel j
  have hc := renameInto cell j Δ keep
  rw [consGraphRename] at hc
  have earlier := renameInto prior j Δ keep
  rw [eachRename] at earlier
  apply optionGraphCases (advance p L) (coords c t (suc start) h) (finishAt q L c t start w m)
  · intro γ k Θ retain absent
    rw [coordsRename,sucRelabel] at absent
    rw [finishAtRename]
    have cell' := renameInto hc k Θ retain
    rw [consGraphRename] at cell'
    have proof := renameInto oldFinish k Θ retain
    rw [finishAtRename] at proof
    have first : D B Θ (genuineHead p L (c.relabel k) (t.relabel k) (suc (start.relabel k))
        (w.relabel k) (h.relabel k) (tail.relabel k) z) := andI cell' absent
    have rule := closedApply
      (exact_OpenFinishCons B p L γ (suc (m.relabel k)) (c.relabel k) (t.relabel k)
        (suc (start.relabel k)) (w.relabel k) (h.relabel k) (tail.relabel k) z) first
    have rest := mp (andL rule) proof
    have no : D B Θ (programGraph (finish p L) z (args4 (c.relabel k) (t.relabel k) z (tail.relabel k))) := by
      obtain ⟨d⟩ := exact_OpenNoCurrentFinishZero B p L γ (c.relabel k) (t.relabel k) (tail.relabel k)
      exact ⟨ID1Completion.InternalPositiveUnfoldingSupportProof.weakenClosed d Θ⟩
    obtain ⟨bad⟩ := valueUnique (finish p L) (suc (m.relabel k)) z
      (args4 (c.relabel k) (t.relabel k) z (tail.relabel k)) rest no
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro γ k Θ next retain advanced
    rw [coordsRename,sucRelabel] at advanced
    rw [finishAtRename]
    have cell' := renameInto hc k Θ retain
    rw [consGraphRename] at cell'
    have proof := renameInto oldFinish k Θ retain
    rw [finishAtRename] at proof
    have ih := renameInto earlier k Θ retain
    rw [eachRename] at ih
    let c' := c.relabel k
    let t' := t.relabel k
    let a := start.relabel k
    let w' := w.relabel k
    let h' := h.relabel k
    let u := tail.relabel k
    let m' := m.relabel k
    have oldRule := closedApply
      (exact_OpenFinishCons B p L γ (suc m') c' t' (suc a) w' h' u (suc next))
      (andI cell' advanced)
    have oldTail : D B Θ (finishAt p L c' t' next u m') := mp (andL oldRule) proof
    have newTail := mp (atStart p q L c' t' next u m' ih) oldTail
    have newStep := moveAdvance p q L replay c' t' a h' next advanced
    have newRule := closedApply
      (exact_OpenFinishCons B q L γ (suc m') c' t' (suc a) w' h' u (suc next))
      (andI cell' newStep)
    exact mp (andR newRule) newTail

private theorem gapLaw (p q : Program 5) (L : Program 3) (ctx ty target : OTerm α) :
    D B Γ (gapRule (finishMotive p q L ctx ty target)) := by
  let w : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let bad := malformed w
  have absent : D B (bad :: Γ.map weaken) bad := hyp
  have row : D B (bad :: Γ.map weaken)
      (eachStart p q L (ctx.relabel Sum.inl) (ty.relabel Sum.inl) w (target.relabel Sum.inl)) := by
    apply uniformStart
    intro β j Δ start keep old
    have near := renameInto absent j Δ keep
    rw [gapRename] at near
    exact badFinish p L _ _ start _ _ _ near old
  obtain ⟨done⟩ := row
  exact ⟨Derivation.universalIntroduction (Derivation.implicationIntroduction done)⟩

private theorem consLaw (p q : Program 5) (L : Program 3) (replay : OpenRawImplication p q)
    (ctx ty target : OTerm α) : D B Γ (consRule (finishMotive p q L ctx ty target)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (consBody (finishMotive p q L ctx ty target))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let w : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph w h t
  let I := eachStart p q L (ctx.relabel j) (ty.relabel j) t (target.relabel j)
  let Δ := I :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (finishMotive p q L ctx ty target) 2).imp
      (atIndex (finishMotive p q L ctx ty target) 0)))
  simp only [motiveIndex]
  have cell : D B Δ C := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have prior : D B Δ I := hyp
  exact impI (impI (replayCons p q L replay (ctx.relabel j) (ty.relabel j) w
    (target.relabel j) h t cell prior))

private theorem replayFinish (p q : Program 5) (L : Program 3) (replay : OpenRawImplication p q)
    (ctx ty start cert target : OTerm α) (old : D B Γ (finishAt p L ctx ty start cert target)) :
    D B Γ (finishAt q L ctx ty start cert target) := by
  have base : D B Γ (atCode (finishMotive p q L ctx ty target) z) := by
    rw [motiveCode]
    apply uniformStart
    intro β j Δ a _ held
    rw [zRelabel] at held ⊢
    let c := ctx.relabel j
    let t := ty.relabel j
    let b := target.relabel j
    have same := valueUnique (finish p L) (suc a) (suc b) (args4 c t (suc a) z)
      (finishNil p L c t a) held
    exact outputTransport (finish q L) (suc a) (suc b) (args4 c t (suc a) z)
      same (finishNil q L c t a)
  have ind := atTerm B α Γ (finishMotive p q L ctx ty target) cert
    (andI base (andI (gapLaw p q L ctx ty target) (consLaw p q L replay ctx ty target)))
  rw [motiveCode] at ind
  exact mp (atStart p q L ctx ty start cert target ind) old

theorem exact_OpenPathReplay : OpenPathReplay := by
  intro p q i cv tv L raw B α Γ source cert target held
  let P := rawWithTarget i cv tv p L
  let Q := rawWithTarget i cv tv q L
  have replay : OpenRawImplication P Q := by
    intro B α Γ xs h
    have parts := conjunctionRecover p (targetGate i cv tv L) xs h
    exact conjunctionAccept q (targetGate i cv tv L) xs (raw B α Γ xs (andL parts)) (andR parts)
  have reports := NumberedWindowInternalSparseAddressPositiveOpenForwardProof.forward cv tv P L source cert target held
  apply reportsCases cv tv P L source cert target
    (programGraph (addressPositive cv tv Q L) (suc z) ![source,cert,target]) reports
  intro β j Δ ctx ty a b _ fields
  rw [acceptedRename]
  let s := source.relabel j
  let e := cert.relabel j
  let t := target.relabel j
  have old : D B Δ (positiveAt P L ctx ty a e b) := andR (andR (andR (andR fields)))
  have rows := fromPositive P L ctx ty a e b old
  have progressed := replayFinish P Q L replay ctx ty a e b (andR rows)
  have fresh := toPositive Q L ctx ty a e b (andI (andL rows) progressed)
  have witnesses := supply cv tv Q L s e t ctx ty a b
    (andI (andL fields) (andI (andL (andR fields)) (andI (andL (andR (andR fields)))
      (andI (andL (andR (andR (andR fields)))) fresh))))
  exact NumberedWindowInternalSparseAddressPositiveOpenBackwardProof.backward cv tv Q L s e t witnesses

#print axioms exact_OpenPathReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayProofV1
