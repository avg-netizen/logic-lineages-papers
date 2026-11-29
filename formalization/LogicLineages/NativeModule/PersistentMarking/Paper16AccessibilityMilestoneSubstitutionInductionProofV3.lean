module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowTypeApplicationRuleChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Proofs of the statements frozen in
`Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3` (scoped successor of Fable C):
the structural induction under computable substitution (map row S1) as a derivation in the
ID₁ calculus from the named rows `Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows`.

* `exact_BoundVariablesComputable` (N4 from its two rows): the neutral lemma applied to the
  one-step law of bound variables.
* `exact_SubstitutionInductionFromRows` (S1): natural induction on the depth bound of the
  uninstantiated address (`natInduction`), with invariant `claim` — the stack, the address and
  its instance are universally quantified inside. Zero: `depthZero`. Successor: the shape split
  `shape`, then one case per class. Free variables and bottoms: `instFree`/`instBottom` with
  N3/N2. Bound variables: the environment condition itself. Applications: `instApplication`,
  the induction hypothesis at both parts, arrow elimination. Lambdas: `instLambda`, the lambda
  fact (`exact_LambdaFactFromReducts` at the row `lambdaReducts`), whose instance premise is the
  induction hypothesis at the body with the pushed stack (`pushedEnvironment`). Constructors:
  `instHead`, the induction hypothesis at each argument, `constructorFact`.
* `exact_TypedComputabilityFromSubstitution`: S1 at the empty stack (`emptyEnvironment`,
  `instEmpty`) and the guard equation.
* `exact_NeutralReductsFromSubstitution`, `exact_LambdaInstancesFromSubstitution`: the two rows
  of `…TypedRowsTargetsV2` that contain S1.

Frozen successor target95a2c752a0ff6f6d732e6a765d9b35c99c2baeb4e2da522f27d41dd29b367901.
The lambda call retains real app/hop facts under the same actual renaming.
No new arithmetic: every arithmetic fact used is a field of `Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows`, a field of the
joined rules, or one of the two named premises `DirectPreservesType`, `BetaTargetTyped`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc z eqn zRelabel sucRelabel bindEmbedding nextEmbedding nextTerm varBind)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourcePresentation (Data sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowTypeApplicationRuleChecks (exact_ApplicationElimination)
open NumberedWindowInternalNeutralFactsTargets (D FactsAt atom direct reducts)
open NumberedWindowInternalNeutralFactsSyntaxProof (reductsIntro)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalProbeTargets (typedAt typeCode)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow TypedCarrierComputability)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open Paper16AccessibilityMilestoneTypedRowsProofV2
  (exact_WindowNeutralFacts exact_LambdaFactFromReducts)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (edgeRename')
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

section Logic
variable {body : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

/-- A derivation renamed into a context, with its formula rewritten by a renaming law. -/
theorem renamed {f : Formula α} {f' : Formula β} (h : Nonempty (Derivation body Γ f))
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (e : f.relabel j = f') : Nonempty (Derivation body Δ f') := by
  subst e
  exact renameInto h j Δ keep

/-- Introduction of a universal block over an implication: the continuation receives the
extended context, the inclusion of the old one, and the hypothesis. -/
theorem blockIntro (k : Nat) (hypothesis goal : Formula (α ⊕ Fin k))
    (core : ∀ Δ : List (Formula (α ⊕ Fin k)), (∀ p ∈ Γ, p.relabel Sum.inl ∈ Δ) →
      Nonempty (Derivation body Δ hypothesis) → Nonempty (Derivation body Δ goal)) :
    Nonempty (Derivation body Γ (allBlock (hypothesis.imp goal))) :=
  introduction body α k Γ (hypothesis.imp goal)
    (impI (core _ (fun p hp => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hyp))

end Logic

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The invariant on the window. -/
@[expose] abbrev claimOn (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) {α : Type}
    (n : OTerm α) : Formula α :=
  claim A.presentation c (windowApp A) (chosenH A.probes W) P (K.map formulaType) n

/-- One instance of the window's environment condition. -/
theorem envApply (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (σ : Ty)
    (hσ : σ ∈ K) {α : Type} {Γ : List (Formula α)} (e b w : OTerm α)
    (env : D A.presentation c Γ (environmentOn A c P e))
    (held : D A.presentation c Γ (carrierOn A c b))
    (isBound : D A.presentation c Γ (atom P.bound b))
    (typed : D A.presentation c Γ (typedOn A σ b))
    (inst : D A.presentation c Γ (instantiated P e b w)) :
    D A.presentation c Γ (computableOn A σ w) :=
  environmentApply A.presentation c (windowApp A) (chosenH A.probes W) P (K.map formulaType)
    (formulaType σ) (List.mem_map.mpr ⟨σ, hσ, rfl⟩) e b w env held isBound typed inst

/-- One instance of the window's invariant. -/
theorem clmApply (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (τ : Ty)
    (hτ : τ ∈ K) {α : Type} {Γ : List (Formula α)} (n q e r : OTerm α)
    (ih : D A.presentation c Γ (claimOn A c P n))
    (depth : D A.presentation c Γ (depthAt P n q))
    (held : D A.presentation c Γ (carrierOn A c q))
    (typed : D A.presentation c Γ (typedOn A τ q))
    (env : D A.presentation c Γ (environmentOn A c P e))
    (inst : D A.presentation c Γ (instantiated P e q r)) :
    D A.presentation c Γ (computableOn A τ r) :=
  claimApply A.presentation c (windowApp A) (chosenH A.probes W) P (K.map formulaType)
    (formulaType τ) (List.mem_map.mpr ⟨τ, hτ, rfl⟩) n q e r ih depth held typed env inst

/-- N4: a bound-variable carrier is computable at every type. -/
theorem boundComputable (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (joined : JoinedAt A L₀ U c) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) {α : Type} {Γ : List (Formula α)}
    (x : OTerm α) (held : D A.presentation c Γ (carrierOn A c x))
    (isBound : D A.presentation c Γ (atom P.bound x)) :
    D A.presentation c Γ (formula (windowApp A) τ x) := by
  have facts := exact_WindowNeutralFacts S K W A L₀ U c joined τ
  apply facts.neutral α Γ x held (rows.boundNeutral α Γ x isBound)
  apply reductsIntro A.presentation (windowApp A) (windowHop A) c τ x
  intro β j Δ y keep step
  exact facts.bottom β Δ y (joined.arithmetic.directCarrier β Δ (x.relabel j) y step)
    (rows.boundStep β Δ (x.relabel j) y (renamed held j Δ keep (carrierRename _ _ _ _ _))
      (renamed isBound j Δ keep (atomRename' _ _ _)) step)

theorem exact_BoundVariablesComputable : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.BoundVariablesComputable := by
  intro S K W A L₀ U c P joined rows τ α Γ x held isBound
  exact boundComputable A L₀ U c P joined rows τ x held isBound

/-- The empty stack satisfies the environment condition. -/
theorem emptyEnvironment (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (joined : JoinedAt A L₀ U c) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P)
    {α : Type} (Γ : List (Formula α)) :
    D A.presentation c Γ (environmentOn A c P (numeral P.empty)) := by
  apply conjunctionIntro
  intro f hf
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hf
  refine blockIntro 2 _ _ ?_
  intro Δ _ H
  have inst := andR (andR (andR H))
  rw [numeralRename] at inst
  obtain ⟨kw, bw⟩ := rows.emptyBound _ Δ _ _ (andL H) (andL (andR H)) inst
  exact boundComputable A L₀ U c P joined rows σ _ kw bw

/-- One bound variable under a pushed stack. -/
theorem pushedCore (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P) (σ ρ : Ty) (hσ : σ ∈ K)
    (hρ : ρ ∈ K) {α : Type} {Γ : List (Formula α)} (u e s b w : OTerm α)
    (env : D A.presentation c Γ (environmentOn A c P e))
    (arg : D A.presentation c Γ (computableOn A σ u))
    (push : D A.presentation c Γ (pushed P (formulaType σ) u e s))
    (held : D A.presentation c Γ (carrierOn A c b))
    (isBound : D A.presentation c Γ (atom P.bound b))
    (typed : D A.presentation c Γ (typedOn A ρ b))
    (inst : D A.presentation c Γ (instantiated P s b w)) :
    D A.presentation c Γ (computableOn A ρ w) := by
  refine rows.pushBound σ ρ hσ hρ α Γ u e s b w _ push held isBound typed inst ?_ ?_
  · intro eq
    subst eq
    exact computableRewrite _ _ (eqnSymm hyp) (wk arg)
  · intro β j Δ b' keep kb bb tb ib
    rw [computableRename]
    exact envApply A c P ρ hρ _ b' _
      (renamed env j Δ keep (environmentRename _ _ _ _ _ _ _ _)) kb bb tb ib

/-- A stack of computable arguments stays one after pushing a computable argument. -/
theorem pushedEnvironment (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (P : StackPrograms) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P) (σ : Ty) (hσ : σ ∈ K)
    {α : Type} {Γ : List (Formula α)} (u e s : OTerm α)
    (env : D A.presentation c Γ (environmentOn A c P e))
    (arg : D A.presentation c Γ (computableOn A σ u))
    (push : D A.presentation c Γ (pushed P (formulaType σ) u e s)) :
    D A.presentation c Γ (environmentOn A c P s) := by
  apply conjunctionIntro
  intro f hf
  obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hf
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hρ'
  refine blockIntro 2 _ _ ?_
  intro Δ keep H
  exact pushedCore A L₀ U c P rows σ ρ hσ hρ (u.relabel Sum.inl) (e.relabel Sum.inl)
    (s.relabel Sum.inl) _ _
    (renamed env Sum.inl Δ keep (environmentRename _ _ _ _ _ _ _ _))
    (renamed arg Sum.inl Δ keep (computableRename _ _ _ _))
    (renamed push Sum.inl Δ keep (pushedRename _ _ _ _ _ _))
    (andL H) (andL (andR H)) (andL (andR (andR H))) (andR (andR (andR H)))

/-- The successor step at one address: the shape split and one case per class. -/
theorem caseAnalysis (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (joined : JoinedAt A L₀ U c) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P)
    (τ : Ty) (hτ : τ ∈ K) {α : Type} {Γ : List (Formula α)} (n q e r : OTerm α)
    (ih : D A.presentation c Γ (claimOn A c P n))
    (dq : D A.presentation c Γ (depthAt P (suc n) q))
    (kq : D A.presentation c Γ (carrierOn A c q))
    (tq : D A.presentation c Γ (typedOn A τ q))
    (env : D A.presentation c Γ (environmentOn A c P e))
    (inst : D A.presentation c Γ (instantiated P e q r)) :
    D A.presentation c Γ (computableOn A τ r) := by
  refine rows.shape τ hτ α Γ n q _ dq kq tq ?_ ?_ ?_ ?_ ?_ ?_
  · -- free variable
    obtain ⟨kr, fr⟩ := rows.instFree α (atom freeSource q :: Γ) e q r (wk kq) hyp (wk inst)
    exact (exact_WindowNeutralFacts S K W A L₀ U c joined (formulaType τ)).variableCase α _ r
      kr fr
  · -- bottom
    obtain ⟨kr, br⟩ := rows.instBottom α (atom bottomSource q :: Γ) e q r (wk kq) hyp (wk inst)
    exact (exact_WindowNeutralFacts S K W A L₀ U c joined (formulaType τ)).bottom α _ r kr br
  · -- bound variable: the environment condition
    exact envApply A c P τ hτ e q r (wk env) (wk kq) hyp (wk tq) (wk inst)
  · -- constructor
    obtain ⟨⟨kr, tr, hr⟩, args⟩ := rows.instHead τ hτ α (atom P.head q :: Γ) n e q r
      (wk dq) (wk kq) (wk tq) hyp (wk inst)
    refine rows.constructorFact τ hτ α _ r kr tr hr ?_
    apply conjunctionIntro
    intro f hf
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hf
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
    refine blockIntro 1 _ _ ?_
    intro Δ keep H
    refine args σ hσ (α ⊕ Fin 1) Sum.inl Δ _ _ keep (andL H) (andR H) ?_
    intro γ k Ω b keepΩ db kb tb ib
    rw [computableRename]
    exact clmApply A c P σ hσ _ b _ _
      (renamed (renamed (wk ih) Sum.inl Δ keep (claimRename _ _ _ _ _ _ _ _)) k Ω keepΩ
        (claimRename _ _ _ _ _ _ _ _))
      db kb tb
      (renamed (renamed (wk env) Sum.inl Δ keep (environmentRename _ _ _ _ _ _ _ _)) k Ω keepΩ
        (environmentRename _ _ _ _ _ _ _ _))
      ib
  · -- lambda
    intro σ ρ eq
    subst eq
    obtain ⟨hσ, hρ⟩ := rows.arrowClosed σ ρ hτ
    obtain ⟨⟨kr, tr, nr⟩, beta⟩ := rows.instLambda σ ρ hτ α
      ((atom neutralSource q).not :: Γ) n e q r (wk dq) (wk kq) (wk tq) hyp (wk inst)
    refine exact_LambdaFactFromReducts S K W A L₀ U c joined rows.lambdaReducts
      (formulaType σ) (formulaType ρ) α _ r kr tr nr ?_
    intro β j Δ u t y keep cu acc step
    intro γ k Ω ctx result dom cod fn arg sc st after q' r' d e' f a bind body keepΩ ux uu
      parsed aligned
    have keepBoth : ∀ φ ∈ ((atom neutralSource q).not :: Γ), φ.relabel (k ∘ j) ∈ Ω :=
      fun φ hφ => by simpa only [formulaRelabelComposition] using keepΩ _ (keep φ hφ)
    rw [FirstOrder.Language.Term.relabel_relabel] at ux parsed
    have actualApp := renameInto acc k Ω keepΩ
    rw [acceptsRename] at actualApp
    simp only [FirstOrder.Language.Term.relabel_relabel] at actualApp
    have actualHop := renameInto step k Ω keepΩ
    rw [show (direct A.presentation (windowHop A) c t y).relabel k =
      direct A.presentation (windowHop A) c (t.relabel k) (y.relabel k) from
      edgeRename' _ _ _ _ _ _] at actualHop
    refine beta γ (k ∘ j) Ω (u.relabel k) (y.relabel k) (t.relabel k) ctx result dom cod fn arg sc st after
      q' r' d e' f a bind body _ keepBoth ux uu actualApp actualHop parsed aligned ?_
    intro δ m Θ b s keepΘ db kb tb pushD instD
    rw [computableRename, computableRename]
    have ih2 := renamed (renamed (wk ih) (k ∘ j) Ω keepBoth (claimRename _ _ _ _ _ _ _ _)) m Θ
      keepΘ (claimRename _ _ _ _ _ _ _ _)
    have env2 := renamed (renamed (wk env) (k ∘ j) Ω keepBoth
      (environmentRename _ _ _ _ _ _ _ _)) m Θ keepΘ (environmentRename _ _ _ _ _ _ _ _)
    have cu2 := renamed (renamed cu k Ω keepΩ (computableRename _ _ _ _)) m Θ keepΘ
      (computableRename _ _ _ _)
    have envS := pushedEnvironment A L₀ U c P rows σ hσ _ _ s env2 cu2 pushD
    exact clmApply A c P ρ hρ _ b s _ ih2 db kb tb envS instD
  · -- application
    intro σ hστ β j Δ x u keep dx kx tx du ku tu acc
    obtain ⟨hσ, _⟩ := rows.arrowClosed σ τ hστ
    rw [computableRename]
    refine rows.instApplication σ τ hστ β Δ (e.relabel j) x u (q.relabel j) (r.relabel j) _
      kx tx ku tu acc (renamed inst j Δ keep (instantiatedRename _ _ _ _ _)) ?_
    intro γ k Ω rx ru keepΩ ix iu accR
    rw [computableRename]
    have ih2 := renamed (renamed ih j Δ keep (claimRename _ _ _ _ _ _ _ _)) k Ω keepΩ
      (claimRename _ _ _ _ _ _ _ _)
    have env2 := renamed (renamed env j Δ keep (environmentRename _ _ _ _ _ _ _ _)) k Ω keepΩ
      (environmentRename _ _ _ _ _ _ _ _)
    have cx := clmApply A c P (.arrow σ τ) hστ _ _ _ rx ih2
      (renamed dx k Ω keepΩ (depthAtRename _ _ _ _))
      (renamed kx k Ω keepΩ (carrierRename _ _ _ _ _))
      (renamed tx k Ω keepΩ (typedRename _ _ _ _)) env2 ix
    have cu := clmApply A c P σ hσ _ _ _ ru ih2
      (renamed du k Ω keepΩ (depthAtRename _ _ _ _))
      (renamed ku k Ω keepΩ (carrierRename _ _ _ _ _))
      (renamed tu k Ω keepΩ (typedRename _ _ _ _)) env2 iu
    exact exact_ApplicationElimination (sourceBody A.presentation c) (windowApp A)
      (formulaType σ) (formulaType τ) γ Ω rx ru _ cx accR cu

/-- The invariant at depth zero. -/
theorem claimZero (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P) {α : Type}
    (Γ : List (Formula α)) : D A.presentation c Γ (claimOn A c P z) := by
  apply conjunctionIntro
  intro f hf
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hf
  refine blockIntro 3 _ _ ?_
  intro Δ _ H
  have dz := andL H
  rw [zRelabel] at dz
  exact exfalso (rows.depthZero _ Δ _ dz)

/-- The invariant passes from `n` to `n + 1`. -/
theorem claimStep (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (joined : JoinedAt A L₀ U c) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P)
    {α : Type} {Γ : List (Formula α)} (n : OTerm α)
    (ih : D A.presentation c Γ (claimOn A c P n)) :
    D A.presentation c Γ (claimOn A c P (suc n)) := by
  apply conjunctionIntro
  intro f hf
  obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hf
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
  refine blockIntro 3 _ _ ?_
  intro Δ keep H
  have dq := andL H
  rw [sucRelabel] at dq
  exact caseAnalysis A L₀ U c P joined rows τ hτ _ _ _ _
    (renamed ih Sum.inl Δ keep (claimRename _ _ _ _ _ _ _ _)) dq (andL (andR H))
    (andL (andR (andR H))) (andL (andR (andR (andR H)))) (andR (andR (andR (andR H))))

/-- The invariant at every depth bound, by natural induction in the calculus. -/
theorem claimAll (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (joined : JoinedAt A L₀ U c) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P)
    {α : Type} {Γ : List (Formula α)} (n : OTerm α) :
    D A.presentation c Γ (claimOn A c P n) := by
  let k : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let theta : Formula (α ⊕ Fin 1) :=
    claim A.presentation c (windowApp A) (chosenH A.probes W) P (K.map formulaType) k
  have hz : D A.presentation c Γ (instantiate theta (emb z)) := by
    simpa only [theta, k, instantiate, bindEmbedding, claimSubst, varBind] using
      (claimZero A L₀ U c P rows Γ)
  have hs : D A.presentation c (theta :: Γ.map weaken) (successorInstance theta) := by
    have h := claimStep A L₀ U c P joined rows (Γ := theta :: Γ.map weaken) k hyp
    simpa only [theta, k, successorInstance, nextEmbedding, claimSubst, nextTerm,
      FirstOrder.Language.Term.subst, Sum.elim_inr] using h
  obtain ⟨hz⟩ := hz
  obtain ⟨hs⟩ := hs
  have h := Derivation.universalElimination (emb n) (natInduction theta hz hs)
  simpa only [theta, k, instantiate, bindEmbedding, claimSubst, varBind] using Nonempty.intro h

theorem exact_SubstitutionInductionFromRows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionInductionFromRows := by
  intro S K W A L₀ U c P joined rows τ hτ α Γ e q r kq tq env inst
  refine rows.depthTotal α Γ q _ kq ?_
  intro β j Δ n keep dq
  rw [computableRename]
  exact caseAnalysis A L₀ U c P joined rows τ hτ n _ _ _ (claimAll A L₀ U c P joined rows n) dq
    (renamed kq j Δ keep (carrierRename _ _ _ _ _))
    (renamed tq j Δ keep (typedRename _ _ _ _))
    (renamed env j Δ keep (environmentRename _ _ _ _ _ _ _ _))
    (renamed inst j Δ keep (instantiatedRename _ _ _ _ _))

/-- Every typed carrier is computable: S1 at the empty stack. -/
theorem allComputable (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (joined : JoinedAt A L₀ U c) (rows : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.SubstitutionRows A L₀ U c P)
    (τ : Ty) (hτ : τ ∈ K) {α : Type} {Γ : List (Formula α)} (q : OTerm α)
    (held : D A.presentation c Γ (carrierOn A c q))
    (typed : D A.presentation c Γ (typedOn A τ q)) :
    D A.presentation c Γ (computableOn A τ q) :=
  exact_SubstitutionInductionFromRows S K W A L₀ U c P joined rows τ hτ α Γ (numeral P.empty)
    q q held typed (emptyEnvironment A L₀ U c P joined rows Γ) (rows.instEmpty α Γ q held)

theorem exact_TypedComputabilityFromSubstitution : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.TypedComputabilityFromSubstitution := by
  intro S K W A L₀ U c P guard joined rows τ hτ α Γ q held typed
  rw [guard]
  exact allComputable A L₀ U c P joined rows τ hτ q held typed

theorem exact_NeutralReductsFromSubstitution : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.NeutralReductsFromSubstitution := by
  intro S K W A L₀ U c P joined rows preserved τ hτ α Γ q held typed _
  apply reductsIntro A.presentation (windowApp A) (windowHop A) c (formulaType τ) q
  intro β j Δ y keep step
  exact allComputable A L₀ U c P joined rows τ hτ y
    (joined.arithmetic.directCarrier β Δ (q.relabel j) y step)
    (preserved τ hτ β Δ (q.relabel j) y (renamed held j Δ keep (carrierRename _ _ _ _ _))
      (renamed typed j Δ keep (typedRename _ _ _ _)) step)

theorem exact_LambdaInstancesFromSubstitution : Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3.LambdaInstancesFromSubstitution := by
  intro S K W A L₀ U c P joined rows target σ τ hστ α Γ x held typed shape
  obtain ⟨_, hτ⟩ := rows.arrowClosed σ τ hστ
  intro β j Δ u t y keep cu acc step
  have shape' : D A.presentation c Δ ((atom neutralSource x).relabel j).not :=
    renameInto shape j Δ keep
  rw [atomRename'] at shape'
  have out := target σ τ hστ β Δ (x.relabel j) u t y
    (renamed held j Δ keep (carrierRename _ _ _ _ _))
    (renamed typed j Δ keep (typedRename _ _ _ _)) shape' acc step
  intro γ k Ω ctx result dom cod fn arg sc st after q r d e f a bind body keepΩ ux uu parsed
    aligned
  have both := out γ k Ω ctx result dom cod fn arg sc st after q r d e f a bind body keepΩ ux uu
    parsed aligned
  rw [conjunctionRename, carrierRename, typedRename] at both
  rw [computableRename]
  exact allComputable A L₀ U c P joined rows τ hτ (y.relabel k) (andL both) (andR both)

#print axioms exact_BoundVariablesComputable
#print axioms exact_SubstitutionInductionFromRows
#print axioms exact_TypedComputabilityFromSubstitution
#print axioms exact_NeutralReductsFromSubstitution
#print axioms exact_LambdaInstancesFromSubstitution

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV3
