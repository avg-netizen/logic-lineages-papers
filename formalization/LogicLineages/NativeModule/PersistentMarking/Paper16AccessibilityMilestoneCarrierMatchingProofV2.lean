module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPositiveCertificateRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationReinstallUniqueChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeAlignmentSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowTypeFormulaSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityDownwardSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalDerivationRenamingSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! Proof of the statements frozen in
`Paper16AccessibilityMilestoneCarrierMatchingTargetsV2` (Fable C2, 28 November 2026): backward
application matching on carriers (map row N7) as a composition of accepted laws.

* `matchedFromEarlier`: an accepted application `w` of the earlier function `f` is the wanted
  witness. The forward rule (`forward` of the joined rules) sends it along the path `f → g` to
  an accepted application of `g` reached from `w`; that application is `v` by uniqueness of the
  guarded application (`exact_UniqueGuardedApplication`); the path is moved along the equation
  (`edgeRewrite`, from the substitution law of `edge`).
* `matchedFromReports`: the accepted application of `f` exists when `f` and `u` are scalar
  carriers whose address reports share the context and fit as function and argument: K2 for
  arbitrary carriers (`GeneralSeedLeast`) gives the least representative of the application
  seed, and `exact_OpenLiteralApplicationFromReportedLeast` rebuilds the acceptance.
* `exact_CarrierMatchingFromSeedLeast`: the reports. The path `f → g` opens to address reports
  of both ends at one context and type (`exact_OpenLiteralPositiveCertificateRows`); the
  acceptance at `g` opens to the parsed operands (`exact_OpenLiteralApplicationRows`); the
  fields of `g` read twice agree (`valueUnique`) and move to `f` (`outputTransport`).
* `exact_CarrierDownwardFromSeedLeast`: with `exact_CarrierDownwardFromMatching`.

No new arithmetic. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge)
open ID1Completion.InternalAccessibilityRulesSyntaxProof (edgeSubst)
open ID1Completion.InternalComputabilityDownwardSyntaxProof (edgeRename)
open ID1Completion.InternalControlGraphSupportProof
  (programRename outputTransport valueUnique equalEqn)
open ID1Completion.InternalDerivationRenamingSyntaxProof (existsRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (z suc eqn emb bindEmbedding liftBind varBind sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.SourcePresentation (Data sourceBody)
open SourceComputabilityFormulaSupportProof (existsOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalDownwardTargets (matched)
open NumberedWindowInternalFreshProbeAlignmentSyntaxProof (carrierRename)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralApplicationRebuildProof
  (exact_OpenLiteralApplicationFromReportedLeast)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralInheritedApplicationProof
  (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalLiteralPositiveCertificateRowsProof
  (exact_OpenLiteralPositiveCertificateRows)
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseApplicationReinstallUniqueChecks
  (exact_UniqueGuardedApplication)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowTypeFormulaSubstitutionProof (acceptsSubst)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp JoinedAt)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp andL andR andI)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
open Paper16AccessibilityMilestoneCarrierDownwardProofV2 (exact_CarrierDownwardFromMatching)
open Paper16AccessibilityMilestoneCarrierMatchingTargetsV2

attribute [local irreducible] programGraph

section Logic
variable {body : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem matchedRename (data : Data) (p : Program 3) (c : Nat) (f u v : OTerm α) (j : α → β) :
    (matched data p c f u v).relabel j =
      matched data p c (f.relabel j) (u.relabel j) (v.relabel j) := by
  simp only [matched, existsRename, conjunctionRename, acceptsRename, edgeRename,
    Term.relabel_relabel, Term.relabel]
  rfl

/-- The witness of `matched`. -/
theorem matchedIntro (data : Data) (p : Program 3) (c : Nat) (f u v w : OTerm α)
    (ha : Nonempty (Derivation body Γ (accepts p f u w)))
    (he : Nonempty (Derivation body Γ (edge data false c w v))) :
    Nonempty (Derivation body Γ (matched data p c f u v)) := by
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := he
  apply Nonempty.intro
  unfold matched
  apply Derivation.existentialIntroduction (emb w)
  simp only [instantiate, bindEmbedding, conjunctionSubst, acceptsSubst, edgeSubst, liftBind,
    varBind]
  exact Derivation.conjunctionIntroduction a b

theorem edgeInstance (data : Data) (odd : Bool) (c : Nat) (x r : OTerm α) :
    instantiate (edge data odd c (x.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1)))
      (emb r) = edge data odd c x r := by
  unfold instantiate
  rw [bindEmbedding, edgeSubst, liftBind, varBind]

/-- A path moves along an equation between its targets. -/
theorem edgeRewrite (data : Data) (odd : Bool) (c : Nat) {x s t : OTerm α}
    (e : Nonempty (Derivation body Γ (eqn s t)))
    (h : Nonempty (Derivation body Γ (edge data odd c x s))) :
    Nonempty (Derivation body Γ (edge data odd c x t)) := by
  obtain ⟨e⟩ := e
  have h' : Nonempty (Derivation body Γ
      (instantiate (edge data odd c (x.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1)))
        (emb s))) := by
    rw [edgeInstance]
    exact h
  obtain ⟨h'⟩ := h'
  have r := Derivation.equalityElimination
    (edge data odd c (x.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb s) (emb t)
    e h'
  rw [edgeInstance] at r
  exact ⟨r⟩

end Logic

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- An accepted application of the earlier function is matched with the given application of
the later one. -/
theorem matchedFromEarlier (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (joined : JoinedAt A L₀ U c) {α : Type} {Γ : List (Formula α)}
    (f g u v w : OTerm α)
    (accF : Nonempty (Derivation (sourceBody A.presentation c) Γ (accepts (windowApp A) f u w)))
    (path : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (edge A.presentation false c f g)))
    (accG : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (accepts (windowApp A) g u v))) :
    Nonempty (Derivation (sourceBody A.presentation c) Γ
      (matched A.presentation (windowApp A) c f u v)) := by
  obtain ⟨image⟩ := joined.forward α Γ f g u w accF path
  let m : α → α ⊕ Fin 1 := Sum.inl
  let t : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let Acc : Formula (α ⊕ Fin 1) := accepts (windowApp A) (g.relabel m) (u.relabel m) t ⊓
    edge A.presentation false c (w.relabel m) t
  let Δ : List (Formula (α ⊕ Fin 1)) := Acc :: Γ.map weaken
  have keep : ∀ a ∈ Γ, a.relabel m ∈ Δ := fun a ha =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have pair : Nonempty (Derivation (sourceBody A.presentation c) Δ Acc) := hyp
  have accG' := renameInto accG m Δ keep
  rw [acceptsRename] at accG'
  have accF' := renameInto accF m Δ keep
  rw [acceptsRename] at accF'
  obtain ⟨same⟩ := exact_UniqueGuardedApplication A.scalar A.least
    (sourceBody A.presentation c) (α ⊕ Fin 1) Δ (g.relabel m) (u.relabel m) t (v.relabel m)
    (andL pair) accG'
  rw [equalEqn] at same
  have reach := edgeRewrite A.presentation false c ⟨same⟩ (andR pair)
  obtain ⟨later⟩ := matchedIntro A.presentation (windowApp A) c (f.relabel m) (u.relabel m)
    (v.relabel m) (w.relabel m) accF' reach
  apply Nonempty.intro
  apply Derivation.existentialElimination image
  change Derivation _ Δ ((matched A.presentation (windowApp A) c f u v).relabel m)
  rw [matchedRename]
  exact later

/-- The matching from fitting address reports of the earlier function and the argument. -/
theorem matchedFromReports (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (joined : JoinedAt A L₀ U c) (seedLeast : GeneralSeedLeast A c) {α : Type}
    {Γ : List (Formula α)} (f g u v ctx dom cod fn arg : OTerm α)
    (kf : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (carrier A.presentation false c f)))
    (su : Nonempty (Derivation (sourceBody A.presentation c) Γ (unary A.scalar (suc z) u)))
    (fAddress : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (addressReport f ctx (rawCons dom cod) fn)))
    (uAddress : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (addressReport u ctx dom arg)))
    (path : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (edge A.presentation false c f g)))
    (accG : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (accepts (windowApp A) g u v))) :
    Nonempty (Derivation (sourceBody A.presentation c) Γ
      (matched A.presentation (windowApp A) c f u v)) := by
  let body := sourceBody A.presentation c
  have sf : Nonempty (Derivation body Γ (unary A.scalar (suc z) f)) :=
    (exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
      false c body α Γ f).mp kf
  have ku : Nonempty (Derivation body Γ (carrier A.presentation false c u)) :=
    (exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
      false c body α Γ u).mpr su
  obtain ⟨found⟩ := seedLeast α Γ f u ctx dom cod fn arg kf ku fAddress uAddress
  let m : α → α ⊕ Fin 1 := Sum.inl
  let kk : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let ψ : Formula (α ⊕ Fin 1) := programGraph A.least (suc kk)
    ![ctx.relabel m, cod.relabel m, (auxiliaryTerm dom cod fn arg).relabel m]
  let Ω : List (Formula (α ⊕ Fin 1)) := ψ :: Γ.map weaken
  have keep : ∀ a ∈ Γ, a.relabel m ∈ Ω := fun a ha =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have found' : Derivation body Γ (existsOne ψ) := found
  have last : Nonempty (Derivation body Ω
      (weaken (matched A.presentation (windowApp A) c f u v))) := by
    change Nonempty (Derivation body Ω
      ((matched A.presentation (windowApp A) c f u v).relabel m))
    rw [matchedRename]
    have fAddress₂ := renameInto fAddress m Ω keep
    rw [addressReportRename, rawConsRename] at fAddress₂
    have uAddress₂ := renameInto uAddress m Ω keep
    rw [addressReportRename] at uAddress₂
    have fScalar₂ := renameInto sf m Ω keep
    have uScalar₂ := renameInto su m Ω keep
    rw [unaryRename, sucRelabel, zRelabel] at fScalar₂ uScalar₂
    have latest : Nonempty (Derivation body Ω (programGraph A.least (suc kk)
        ![ctx.relabel m, cod.relabel m, (auxiliaryTerm dom cod fn arg).relabel m])) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    rw [auxiliaryRename] at latest
    let y : OTerm (α ⊕ Fin 1) := addressTerm (ctx.relabel m) (cod.relabel m) kk
    have accepted := exact_OpenLiteralApplicationFromReportedLeast A.scalar A.least
      (f.relabel m) (u.relabel m) y (ctx.relabel m) (dom.relabel m) (cod.relabel m)
      (fn.relabel m) (arg.relabel m) kk fAddress₂ uAddress₂ fScalar₂ uScalar₂ latest ⟨refl y⟩
    have app : Nonempty (Derivation body Ω
        (accepts (windowApp A) (f.relabel m) (u.relabel m) y)) := by
      rw [exact_OriginalApplicationAcceptedGraph]
      exact accepted
    have path₂ := renameInto path m Ω keep
    rw [edgeRename] at path₂
    have accG₂ := renameInto accG m Ω keep
    rw [acceptsRename] at accG₂
    exact matchedFromEarlier A L₀ U c joined (f.relabel m) (g.relabel m) (u.relabel m)
      (v.relabel m) y app path₂ accG₂
  obtain ⟨last⟩ := last
  exact ⟨Derivation.existentialElimination found' last⟩

theorem exact_CarrierMatchingFromSeedLeast : CarrierMatchingFromSeedLeast := by
  intro S K W A L₀ U c joined seedLeast α Γ f g u v kf path accG
  let body := sourceBody A.presentation c
  apply exact_OpenLiteralPositiveCertificateRows A.scalar A.contextGuard A.typeGuard
    (rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least) A.least c f g
    (matched A.presentation (windowApp A) c f u v) path
  intro β j Δ ctx ty before after route keep atF atG _ _ _
  rw [matchedRename]
  have accG₁ := renameInto accG j Δ keep
  rw [acceptsRename] at accG₁
  have held : Nonempty (Derivation body Δ
      (programGraph (applicationGuard A.scalar A.least) (suc z)
        ![g.relabel j, u.relabel j, v.relabel j])) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact accG₁
  apply exact_OpenLiteralApplicationRows A.scalar A.least (g.relabel j) (u.relabel j)
    (v.relabel j)
    (matched A.presentation (windowApp A) c (f.relabel j) (u.relabel j) (v.relabel j)) held
  intro γ k Ω ctx₂ result dom cod fn arg atResult keepΩ _ su parsed _ _
  rw [matchedRename]
  have atF₂ := renameInto atF k Ω keepΩ
  have atG₂ := renameInto atG k Ω keepΩ
  rw [addressReportRename] at atF₂ atG₂
  have kf₂ := renameInto (renameInto kf j Δ keep) k Ω keepΩ
  rw [carrierRename, carrierRename] at kf₂
  have path₂ := renameInto (renameInto path j Δ keep) k Ω keepΩ
  rw [edgeRename, edgeRename] at path₂
  have accG₂ := renameInto accG₁ k Ω keepΩ
  rw [acceptsRename] at accG₂
  -- the parsed operands of the later function and of the argument
  have uGood := andL (andR parsed)
  have tail := andR (andR (andR parsed))
  have gReports := andL tail
  have uReports := andL (andR tail)
  have resultEq := andL (andR (andR (andR (andR tail))))
  -- the fields of the later function, read twice
  have ctxEq := valueUnique rawContext (ctx.relabel k) ctx₂ ![(g.relabel j).relabel k]
    (andL (andR atG₂)) (andL gReports)
  have tyEq := valueUnique rawResult (ty.relabel k) result ![(g.relabel j).relabel k]
    (andL (andR (andR atG₂))) (andL (andR gReports))
  -- moved to the earlier function
  have fCtx := outputTransport rawContext (ctx.relabel k) ctx₂ ![(f.relabel j).relabel k]
    ctxEq (andL (andR atF₂))
  have fTy := outputTransport rawResult result (rawCons dom cod) ![(f.relabel j).relabel k]
    resultEq
    (outputTransport rawResult (ty.relabel k) result ![(f.relabel j).relabel k] tyEq
      (andL (andR (andR atF₂))))
  have fAddress : Nonempty (Derivation body Ω
      (addressReport ((f.relabel j).relabel k) ctx₂ (rawCons dom cod) (before.relabel k))) :=
    andI (andL atF₂) (andI fCtx (andI fTy (andR (andR (andR atF₂)))))
  have uAddress : Nonempty (Derivation body Ω
      (addressReport ((u.relabel j).relabel k) ctx₂ dom arg)) :=
    andI uGood uReports
  exact matchedFromReports A L₀ U c joined seedLeast ((f.relabel j).relabel k)
    ((g.relabel j).relabel k) ((u.relabel j).relabel k) ((v.relabel j).relabel k) ctx₂ dom cod
    (before.relabel k) arg kf₂ su fAddress uAddress path₂ accG₂

theorem exact_CarrierDownwardFromSeedLeast : CarrierDownwardFromSeedLeast := by
  intro S K W A L₀ U c joined seedLeast
  exact exact_CarrierDownwardFromMatching S K W A L₀ U c joined
    (exact_CarrierMatchingFromSeedLeast S K W A L₀ U c joined seedLeast)

#print axioms exact_CarrierMatchingFromSeedLeast
#print axioms exact_CarrierDownwardFromSeedLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingProofV2
