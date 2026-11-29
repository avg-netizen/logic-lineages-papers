module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowTypeApplicationRuleChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Proofs of the statements frozen in
`Paper16AccessibilityMilestoneLambdaInvariantTargetsV2` (Fable C, 28 November 2026): the lambda
fact (map row B7) as a derivation in the ID₁ calculus from the named rows
`LambdaInvariantRows`.

* `instancesMeta` / `instancesObject`: the instance premise in the continuation format of
  `InstancesComputable` and as the object formula `instancesFormula` are interderivable
  (rows `outcomeTarget`, `targetOutcome`).
* `instancesStep`: the instance premise passes from `x` to a non-neutral direct reduct
  (`instanceStep`, then equality transport or `downward`).
* `invariantStep`: the step of the slice induction. Arrow introduction and the beta application
  rule B2 (`lambdaFromReducts`); the function-side reducts by `lambdaStep`: bottoms by N2, a
  non-neutral reduct by the induction hypothesis at the moved instance
  (`variableInstanceStep`).
* `exact_ObjectLambdaFactFromRows`: `variableTarget` gives an instance at a free variable; it
  is computable by the instance premise and N3, hence in `I` (N6); slice induction on that
  membership (`actualInternalSliceInduction`, `psiShape`).
* `exact_LambdaReductsFromRows`: the frozen row `LambdaReducts`.

No new arithmetic: every arithmetic fact used is a field of `LambdaInvariantRows` or of the
joined rules. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalSliceInduction (sliceBody)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc z eqn)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.SourcePresentation (Data sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowTypeApplicationRuleChecks (exact_ApplicationIntroduction)
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open NumberedWindowInternalNeutralFactsTargets (D FactsAt atom direct reducts)
open NumberedWindowInternalNeutralFactsSyntaxProof (formulaRename reductsRename reductsIntro)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open Paper16AccessibilityMilestoneTypedRowsProofV2
  (exact_WindowNeutralFacts exact_WindowBetaApplication)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2 (renamed blockIntro)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2

section Logic
variable {body : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

/-- A negated atom renamed into a context. -/
theorem notRenamed {test : Program 1} {x : OTerm α}
    (h : Nonempty (Derivation body Γ (atom test x).not)) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) :
    Nonempty (Derivation body Δ (atom test (x.relabel j)).not) := by
  have h' : Nonempty (Derivation body Δ ((atom test x).relabel j).not) := renameInto h j Δ keep
  rw [atomRename'] at h'
  exact h'

end Logic

theorem directRename (data : Data) (h : Program 3) (c : Nat) {α β : Type} (x y : OTerm α)
    (j : α → β) :
    (direct data h c x y).relabel j = direct data h c (x.relabel j) (y.relabel j) :=
  edgeRename' _ _ _ _ _ _

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Arrow introduction with the beta application rule: the lambda fact from the function-side
reducts in the same context (the proof of `exact_LambdaFactFromReducts`, with the reducts as a
hypothesis instead of a global row). -/
theorem lambdaFromReducts (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (joined : JoinedAt A L₀ U c)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x : OTerm α)
    (lower : D A.presentation c Γ
      (reducts A.presentation (windowApp A) (windowHop A) c (.arrow σ τ) x))
    (instances : InstancesComputable A L₀ U c σ τ Γ x) :
    D A.presentation c Γ (formula (windowApp A) (.arrow σ τ) x) := by
  let data := A.presentation
  let p := windowApp A
  apply exact_ApplicationIntroduction (sourceBody data c) p σ τ α Γ x
  let j₁ : α → α ⊕ Fin 1 := Sum.inl
  let j₂ : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 1 := Sum.inl
  let j : α → (α ⊕ Fin 1) ⊕ Fin 1 := j₂ ∘ j₁
  let u : OTerm ((α ⊕ Fin 1) ⊕ Fin 1) := .var (.inl (.inr 0))
  let t : OTerm ((α ⊕ Fin 1) ⊕ Fin 1) := .var (.inr 0)
  let x' := x.relabel j
  let Acc := accepts p x' u t
  let Cu := formula p σ u
  let Δ := Cu :: Acc :: (Γ.map weaken).map weaken
  change D data c Δ (formula p τ t)
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ := by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    rw [← formulaRelabelComposition j₁ j₂]
    apply List.mem_map.mpr
    exact ⟨weaken f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
  have ee := renameInto lower j Δ keep
  rw [reductsRename] at ee
  have app : D data c Δ Acc :=
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have input : D data c Δ Cu := ⟨Derivation.hypothesis List.mem_cons_self⟩
  apply exact_WindowBetaApplication S K W A L₀ U c joined σ τ _ Δ x' u t app ee input
  intro β k Ω y retain step
  have e : x'.relabel k = x.relabel (k ∘ j) := FirstOrder.Language.Term.relabel_relabel j k x
  have a := renameInto app k Ω retain
  change D data c Ω ((accepts p x' u t).relabel k) at a
  rw [acceptsRename, e] at a
  have supply := renameInto input k Ω retain
  change D data c Ω ((formula p σ u).relabel k) at supply
  rw [formulaRename] at supply
  have keepBoth (f : Formula α) (hf : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ω := by
    simpa only [formulaRelabelComposition] using retain _ (keep f hf)
  rw [e]
  exact instances β (k ∘ j) Ω (u.relabel k) (t.relabel k) y keepBoth supply a step

/-- The object instance premise gives the instance premise in the continuation format. -/
theorem instancesMeta (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (bt : Program 3) (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x))
    (shape : D A.presentation c Γ (atom neutralSource x).not)
    (inst : D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ x)) :
    InstancesComputable A L₀ U c σ τ Γ x := by
  intro β j Δ u t y keep cu acc step
  have out := rows.outcomeTarget σ τ β Δ (x.relabel j) u t y
    (renamed held j Δ keep (carrierRename _ _ _ _ _))
    (renamed typed j Δ keep (typedRename _ _ _ _)) (notRenamed shape j Δ keep) acc step
  intro γ k Ω ctx result dom cod fn arg sc st after q r d e f a bind body keepΩ ux uu parsed
    aligned
  have target := out γ k Ω ctx result dom cod fn arg sc st after q r d e f a bind body keepΩ ux
    uu parsed aligned
  rw [betaTargetRename] at target
  rw [computableRename]
  exact instancesApply (windowApp A) bt σ τ _ _ _
    (renamed (renamed inst j Δ keep (instancesRename _ _ _ _ _ _)) k Ω keepΩ
      (instancesRename _ _ _ _ _ _))
    (renamed cu k Ω keepΩ (computableRename _ _ _ _)) target

/-- The instance premise in the continuation format gives the object instance premise. -/
theorem instancesObject (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (bt : Program 3) (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x))
    (shape : D A.presentation c Γ (atom neutralSource x).not)
    (instances : InstancesComputable A L₀ U c σ τ Γ x) :
    D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ x) := by
  refine blockIntro 2 _ _ ?_
  intro Δ keep H
  refine rows.targetOutcome σ τ (α ⊕ Fin 2) Δ (x.relabel Sum.inl) _ _ _
    (renamed held Sum.inl Δ keep (carrierRename _ _ _ _ _))
    (renamed typed Sum.inl Δ keep (typedRename _ _ _ _)) (notRenamed shape Sum.inl Δ keep)
    (andR H) ?_
  intro β j Ω t ctx result dom cod fn arg sc st after q r d e f a bind body keepΩ acc step ux
    uu parsed aligned
  rw [computableRename]
  have keep2 : ∀ φ ∈ Γ, φ.relabel (j ∘ Sum.inl) ∈ Ω := fun φ hφ => by
    simpa only [formulaRelabelComposition] using keepΩ _ (keep φ hφ)
  rw [FirstOrder.Language.Term.relabel_relabel] at acc ux parsed
  have out := instances β (j ∘ Sum.inl) Ω _ t _ keep2
    (renamed (andL H) j Ω keepΩ (computableRename _ _ _ _)) acc step
  have r := out β id Ω ctx result dom cod fn arg sc st after q r d e f a bind body
    (fun φ hφ => by rw [renameIdentity]; exact hφ)
    (by simpa only [FirstOrder.Language.Term.relabel_id] using ux)
    (by simpa only [FirstOrder.Language.Term.relabel_id] using uu)
    (by simpa only [FirstOrder.Language.Term.relabel_id] using parsed)
    (by simpa only [FirstOrder.Language.Term.relabel_id] using aligned)
  rw [renameIdentity] at r
  exact r

/-- The instance premise passes to a non-neutral direct reduct. -/
theorem instancesStep (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (bt : Program 3) (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x y : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x))
    (shape : D A.presentation c Γ (atom neutralSource x).not)
    (step : D A.presentation c Γ (direct A.presentation (windowHop A) c x y))
    (shapeY : D A.presentation c Γ (atom neutralSource y).not)
    (inst : D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ x)) :
    D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ y) := by
  refine blockIntro 2 _ _ ?_
  intro Δ keep H
  have held1 := renamed held Sum.inl Δ keep (carrierRename _ _ _ _ _)
  have typed1 := renamed typed Sum.inl Δ keep (typedRename _ _ _ _)
  have shape1 := notRenamed shape Sum.inl Δ keep
  refine rows.instanceStep σ τ (α ⊕ Fin 2) Δ (x.relabel Sum.inl) (y.relabel Sum.inl) _ _ _
    held1 typed1 shape1 (renamed step Sum.inl Δ keep (directRename _ _ _ _ _ _))
    (notRenamed shapeY Sum.inl Δ keep) (andR H) ?_
  intro β j Ω w keepΩ target disj
  rw [computableRename]
  have held2 := renamed held1 j Ω keepΩ (carrierRename _ _ _ _ _)
  have typed2 := renamed typed1 j Ω keepΩ (typedRename _ _ _ _)
  have shape2 := notRenamed shape1 j Ω keepΩ
  have inst2 := renamed (renamed inst Sum.inl Δ keep (instancesRename _ _ _ _ _ _)) j Ω keepΩ
    (instancesRename _ _ _ _ _ _)
  have cw := instancesApply (windowApp A) bt σ τ _ _ w inst2
    (renamed (andL H) j Ω keepΩ (computableRename _ _ _ _)) target
  obtain ⟨kw, tw⟩ := rows.targetTyped σ τ β Ω _ _ w held2 typed2 shape2 target
  refine orElim disj ?_ ?_
  · exact computableRewrite _ _ (eqnSymm hyp) (wk cw)
  · exact rows.downward τ β _ w _ (wk kw) (wk tw) (wk cw) hyp

/-- The function-side reducts of `x`, given the fact at every non-neutral direct reduct. -/
theorem lambdaReductsCore (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (bt : Program 3) (joined : JoinedAt A L₀ U c)
    (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x))
    (shape : D A.presentation c Γ (atom neutralSource x).not)
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (y : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c (x.relabel j) y) →
      D A.presentation c Δ (typedAt (chosenH A.probes W) (.arrow σ τ) y) →
      D A.presentation c Δ (atom neutralSource y).not →
      D A.presentation c Δ (formula (windowApp A) (.arrow σ τ) y)) :
    D A.presentation c Γ
      (reducts A.presentation (windowApp A) (windowHop A) c (.arrow σ τ) x) := by
  apply reductsIntro A.presentation (windowApp A) (windowHop A) c (.arrow σ τ) x
  intro β j Δ y keep step
  refine rows.lambdaStep σ τ β Δ (x.relabel j) y _
    (renamed held j Δ keep (carrierRename _ _ _ _ _))
    (renamed typed j Δ keep (typedRename _ _ _ _)) (notRenamed shape j Δ keep) step ?_ ?_
  · exact (exact_WindowNeutralFacts S K W A L₀ U c joined (.arrow σ τ)).bottom β _ y
      (wk (joined.arithmetic.directCarrier β Δ (x.relabel j) y step)) hyp
  · exact next β j _ y
      (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keep φ hφ)))
      (wk (wk step)) (wk hyp) hyp

/-- The step of the slice induction on the instance `w`. -/
theorem invariantStep (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (bt : Program 3) (joined : JoinedAt A L₀ U c) (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x u w : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x))
    (shape : D A.presentation c Γ (atom neutralSource x).not)
    (heldU : D A.presentation c Γ (carrierOn A c u))
    (free : D A.presentation c Γ (atom freeSource u))
    (target : D A.presentation c Γ (betaTarget bt x u w))
    (inst : D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ x))
    (ih : D A.presentation c Γ
      (descend A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ w)) :
    D A.presentation c Γ (formula (windowApp A) (.arrow σ τ) x) := by
  refine lambdaFromReducts A L₀ U c joined σ τ x ?_
    (instancesMeta A L₀ U c bt rows σ τ x held typed shape inst)
  refine lambdaReductsCore A L₀ U c bt joined rows σ τ x held typed shape ?_
  intro β j Δ y keep step typedY shapeY
  have held' := renamed held j Δ keep (carrierRename _ _ _ _ _)
  have typed' := renamed typed j Δ keep (typedRename _ _ _ _)
  have shape' := notRenamed shape j Δ keep
  have heldU' := renamed heldU j Δ keep (carrierRename _ _ _ _ _)
  have free' := renamed free j Δ keep (atomRename' _ _ _)
  have instY := instancesStep A L₀ U c bt rows σ τ (x.relabel j) y held' typed' shape' step
    shapeY (renamed inst j Δ keep (instancesRename _ _ _ _ _ _))
  refine rows.variableInstanceStep σ τ β Δ (x.relabel j) y (u.relabel j) (w.relabel j) _
    held' typed' shape' step shapeY heldU' free'
    (renamed target j Δ keep (betaTargetRename _ _ _ _ _)) ?_
  intro γ k Ω w' keepΩ target' edge'
  rw [computableRename]
  have all := descendApply A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ _ w'
    (renamed (renamed ih j Δ keep (descendRename _ _ _ _ _ _ _ _ _)) k Ω keepΩ
      (descendRename _ _ _ _ _ _ _ _ _)) edge'
  exact psiApply A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ w' (y.relabel k)
    ((u.relabel j).relabel k) all
    (renamed (joined.arithmetic.directCarrier β Δ (x.relabel j) y step) k Ω keepΩ
      (carrierRename _ _ _ _ _))
    (renamed typedY k Ω keepΩ (typedRename _ _ _ _)) (notRenamed shapeY k Ω keepΩ)
    (renamed heldU' k Ω keepΩ (carrierRename _ _ _ _ _))
    (renamed free' k Ω keepΩ (atomRename' _ _ _)) target'
    (renamed instY k Ω keepΩ (instancesRename _ _ _ _ _ _))

/-- The premise of the slice induction at the invariant. -/
theorem invariantPremise (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (bt : Program 3) (joined : JoinedAt A L₀ U c)
    (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} (Γ : List (Formula α)) :
    D A.presentation c
      (replacedBody (sliceBody A.presentation c false)
          (psi A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ
            (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken)
      (psi A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ
        (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
  have hH : D A.presentation c
      (replacedBody (sliceBody A.presentation c false)
          (psi A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ
            (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken)
      (carrier A.presentation false c (.var (.inr 0) : OTerm (α ⊕ Fin 1)) ⊓
        descend A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ
          (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
    rw [← psiShape A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ]
    exact hyp
  refine blockIntro 2 _ _ ?_
  intro Ω keepΩ G
  exact invariantStep A L₀ U c bt joined rows σ τ _ _ _ (andL G) (andL (andR G))
    (andL (andR (andR G))) (andL (andR (andR (andR G)))) (andL (andR (andR (andR (andR G)))))
    (andL (andR (andR (andR (andR (andR G)))))) (andR (andR (andR (andR (andR (andR G))))))
    (renamed (andR hH) Sum.inl Ω keepΩ (descendRename _ _ _ _ _ _ _ _ _))

/-- The lambda fact with the object instance premise. -/
theorem objectLambdaFact (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (bt : Program 3)
    (guard : A.probes.applicationGuard =
      NumberedWindowInternalSparseApplicationFrontend.applicationGuard A.scalar A.least)
    (joined : JoinedAt A L₀ U c) (rows : LambdaInvariantRows A L₀ U c bt)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x))
    (shape : D A.presentation c Γ (atom neutralSource x).not)
    (inst : D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ x)) :
    D A.presentation c Γ (formula (windowApp A) (.arrow σ τ) x) := by
  refine rows.variableTarget σ τ α Γ x _ held typed shape ?_
  intro β j Δ u w keep heldU free target
  rw [computableRename]
  have held' := renamed held j Δ keep (carrierRename _ _ _ _ _)
  have typed' := renamed typed j Δ keep (typedRename _ _ _ _)
  have shape' := notRenamed shape j Δ keep
  have inst' := renamed inst j Δ keep (instancesRename _ _ _ _ _ _)
  have cu := (exact_WindowNeutralFacts S K W A L₀ U c joined σ).variableCase β Δ u heldU free
  have cw := instancesApply (windowApp A) bt σ τ _ u w inst' cu target
  obtain ⟨_, tw⟩ := rows.targetTyped σ τ β Δ _ u w held' typed' shape' target
  have cw' : D A.presentation c Δ (formula A.probes.applicationGuard τ w) := by
    rw [guard]
    exact cw
  have member := joined.typedComputableToMember τ β Δ w tw cw'
  have ind := ID1Completion.InternalSliceInductionProof.actualInternalSliceInduction
    A.presentation c β Δ false
    (psi A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ
      (.var (.inr 0) : OTerm (β ⊕ Fin 1))) w
    (invariantPremise A L₀ U c bt joined rows σ τ Δ)
  have all := mp ind member
  rw [psiInstance] at all
  exact psiApply A.presentation c (windowApp A) (chosenH A.probes W) bt σ τ w (x.relabel j) u
    all held' typed' shape' heldU free target inst'

theorem exact_ObjectLambdaFactFromRows : ObjectLambdaFactFromRows := by
  intro S K W A L₀ U c bt guard joined rows σ τ α Γ x held typed shape inst
  exact objectLambdaFact A L₀ U c bt guard joined rows σ τ x held typed shape inst

theorem exact_LambdaReductsFromRows : LambdaReductsFromRows := by
  intro S K W A L₀ U c bt guard joined rows σ τ α Γ x held typed shape instances
  have inst := instancesObject A L₀ U c bt rows σ τ x held typed shape instances
  refine lambdaReductsCore A L₀ U c bt joined rows σ τ x held typed shape ?_
  intro β j Δ y keep step typedY shapeY
  exact objectLambdaFact A L₀ U c bt guard joined rows σ τ y
    (joined.arithmetic.directCarrier β Δ (x.relabel j) y step) typedY shapeY
    (instancesStep A L₀ U c bt rows σ τ (x.relabel j) y
      (renamed held j Δ keep (carrierRename _ _ _ _ _))
      (renamed typed j Δ keep (typedRename _ _ _ _)) (notRenamed shape j Δ keep) step shapeY
      (renamed inst j Δ keep (instancesRename _ _ _ _ _ _)))

#print axioms exact_ObjectLambdaFactFromRows
#print axioms exact_LambdaReductsFromRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantProofV2
