module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! Proof of the statement frozen in
`Paper16AccessibilityMilestoneConstructorInductionTargetsV2` (Fable C2, 28 November 2026): the
lexicographic induction (L) of the constructor case (map rows H2/H3) as a derivation in the ID₁
calculus from the named rows `ConstructorRows`.

Layers, innermost first (plan: `verification/local-fable-trio-2026-11-27/fableC/H2-SOURCE-MAP.md`):

* `smallerFinite` / `smallerOmega`: the induction hypothesis of (L) at a constructor `x` from
  the hypotheses of the four inductions — the meta hypothesis at smaller head ranks, the base
  descent formula, the label hypothesis (`theta3` at the bound, or `labAll` for the label ω),
  the extras descent formula — by the rows `belowFinite` / `belowOmega`.
* `computableFromSmaller`: the row `step` at every listed type.
* `extrasLayer`: slice induction on J of the extra multiset (`actualInternalSliceInduction`
  at the multiset slice, `theta4Shape`).
* `labelAll`: natural induction on the label bound (`natInduction`); zero by `labelZero`, the
  successor by `extrasTotal`, `extrasAccessible` and the extras layer.
* `baseLayer`: slice induction on J of the base multiset; inside, `labelCases`: a finite label
  by `labelAll`, the label ω by the extras layer with `labAll` as label hypothesis.
* `rankAll`: meta-level strong induction on the head rank; `baseTotal`, `baseAccessible`.
* `exact_ConstructorFactFromRows`: `rankTotal`, then the conjunct at the given type.

No new arithmetic: every arithmetic fact used is a field of `ConstructorRows`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalSliceInduction (sliceBody)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc z zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open ID1Completion.SourcePresentation (Data sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2 (renamed blockIntro)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Computability of `x` at each window type at which it is typed. -/
@[expose] abbrev tcOn (A : InstalledWindow S K W) {α : Type} (x : OTerm α) : Formula α :=
  typedComputable (windowApp A) (chosenH A.probes W) (K.map formulaType) x

/-- The window's base layer invariant. -/
@[expose] abbrev th2 (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (r : Nat) {α : Type} (mb : OTerm α) : Formula α :=
  theta2 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) r mb

/-- The window's label layer invariant. -/
@[expose] abbrev th3 (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (r : Nat) {α : Type} (mb n : OTerm α) : Formula α :=
  theta3 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) r mb n

/-- The window's extras layer invariant. -/
@[expose] abbrev th4 (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (top : Bool) (r : Nat) {α : Type} (mb n me : OTerm α) :
    Formula α :=
  theta4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) top r mb n
    me

/-- The window's base descent formula. -/
@[expose] abbrev ds2 (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (r : Nat) {α : Type} (mb : OTerm α) : Formula α :=
  descend2 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) r mb

/-- The window's extras descent formula. -/
@[expose] abbrev ds4 (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (top : Bool) (r : Nat) {α : Type} (mb n me : OTerm α) :
    Formula α :=
  descend4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) top r mb
    n me

/-- The window's label invariant at every finite bound. -/
@[expose] abbrev lall (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (r : Nat) {α : Type} (mb : OTerm α) : Formula α :=
  labAll A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) r mb

/-- The window's label hypothesis of the extras layer. -/
@[expose] abbrev lhyp (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (top : Bool) (r : Nat) {α : Type} (mb n : OTerm α) : Formula α :=
  labHyp A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) top r mb n

/-- The fact at one head rank: every constructor carrier of rank `r` with computable arguments
is computable at each of its types. -/
@[expose] def RankFact (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (r : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (rankIs Q r x) →
    D A.presentation c Γ (tcOn A x)

section Layers

variable (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
  (N : Nat) (rows : ConstructorRows A c P Q N) (r : Nat) (hr : r < N)
  (lower : ∀ r' : Nat, r' < r → RankFact A c P Q r')

include rows in
/-- The row `step` at every listed type. -/
theorem computableFromSmaller {α : Type} {Γ : List (Formula α)} (x : OTerm α)
    (held : D A.presentation c Γ (carrierOn A c x))
    (isHead : D A.presentation c Γ (atom P.head x))
    (args : D A.presentation c Γ (argumentsOn A P x))
    (small : D A.presentation c Γ (smallerOn A c P Q x)) :
    D A.presentation c Γ (tcOn A x) := by
  apply conjunctionIntro
  intro f hf
  obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hf
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
  refine impI ?_
  exact rows.step τ hτ α _ x (wk held) hyp (wk isHead) (wk args) (wk small)

include rows hr lower in
/-- The induction hypothesis of (L) below a constructor with a finite label. -/
theorem smallerFinite {α : Type} {Γ : List (Formula α)} (x mb n me : OTerm α)
    (held : D A.presentation c Γ (carrierOn A c x))
    (isHead : D A.presentation c Γ (atom P.head x))
    (rank : D A.presentation c Γ (rankIs Q r x))
    (base : D A.presentation c Γ (baseOf Q x mb))
    (label : D A.presentation c Γ (labelBelow Q (suc n) x))
    (extras : D A.presentation c Γ (extrasOf Q x me))
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb))
    (ih3 : D A.presentation c Γ (th3 A c P Q r mb n))
    (ih4 : D A.presentation c Γ (ds4 A c P Q false r mb n me)) :
    D A.presentation c Γ (smallerOn A c P Q x) := by
  refine blockIntro 1 _ _ ?_
  intro Δ keep G
  have kv := andL G
  have hv := andL (andR G)
  have av := andL (andR (andR G))
  have below := andR (andR (andR G))
  refine rows.belowFinite r hr (α ⊕ Fin 1) Δ (x.relabel Sum.inl) (.var (.inr 0))
    (mb.relabel Sum.inl) (n.relabel Sum.inl) (me.relabel Sum.inl) _
    (renamed held Sum.inl Δ keep (carrierRename ..))
    (renamed isHead Sum.inl Δ keep (atomRename' ..))
    (renamed rank Sum.inl Δ keep (rankIsRename ..))
    (renamed base Sum.inl Δ keep (baseOfRename ..))
    (renamed label Sum.inl Δ keep (labelSucRename ..))
    (renamed extras Sum.inl Δ keep (extrasOfRename ..))
    kv hv below ?_ ?_ ?_ ?_
  · intro r' hr'
    exact lower r' hr' _ _ _ (wk kv) (wk hv) (wk av) hyp
  · intro β j Ω mb' keepΩ rank' base' edge'
    rw [typedComputableRename]
    have d := renamed (renamed ih2 Sum.inl Δ keep (descend2Rename ..)) j Ω keepΩ
      (descend2Rename ..)
    have t2 := descend2Apply _ _ _ _ _ _ _ r _ mb' d edge'
    exact theta2Apply _ _ _ _ _ _ _ r mb' _ t2
      (renamed kv j Ω keepΩ (carrierRename ..)) (renamed hv j Ω keepΩ (atomRename' ..))
      (renamed av j Ω keepΩ (argumentsRename ..)) rank' base'
  · have t3 := renamed ih3 Sum.inl Δ keep (theta3Rename ..)
    exact theta3Apply _ _ _ _ _ _ _ r _ _ _ (wk t3) (wk kv) (wk hv) (wk av) (andL hyp)
      (andL (andR hyp)) (andR (andR hyp))
  · intro β j Ω me' keepΩ rank' base' label' extras' edge'
    rw [typedComputableRename]
    have d := renamed (renamed ih4 Sum.inl Δ keep (descend4Rename ..)) j Ω keepΩ
      (descend4Rename ..)
    have t4 := descend4Apply _ _ _ _ _ _ _ false r _ _ _ me' d edge'
    exact theta4Apply _ _ _ _ _ _ _ false r _ _ me' _ t4
      (renamed kv j Ω keepΩ (carrierRename ..)) (renamed hv j Ω keepΩ (atomRename' ..))
      (renamed av j Ω keepΩ (argumentsRename ..)) rank' base' label' extras'

include rows hr lower in
/-- The induction hypothesis of (L) below a constructor with the label ω. -/
theorem smallerOmega {α : Type} {Γ : List (Formula α)} (x mb n me : OTerm α)
    (held : D A.presentation c Γ (carrierOn A c x))
    (isHead : D A.presentation c Γ (atom P.head x))
    (rank : D A.presentation c Γ (rankIs Q r x))
    (base : D A.presentation c Γ (baseOf Q x mb))
    (label : D A.presentation c Γ (atom Q.omega x))
    (extras : D A.presentation c Γ (extrasOf Q x me))
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb))
    (ih3 : D A.presentation c Γ (lall A c P Q r mb))
    (ih4 : D A.presentation c Γ (ds4 A c P Q true r mb n me)) :
    D A.presentation c Γ (smallerOn A c P Q x) := by
  refine blockIntro 1 _ _ ?_
  intro Δ keep G
  have kv := andL G
  have hv := andL (andR G)
  have av := andL (andR (andR G))
  have below := andR (andR (andR G))
  refine rows.belowOmega r hr (α ⊕ Fin 1) Δ (x.relabel Sum.inl) (.var (.inr 0))
    (mb.relabel Sum.inl) (me.relabel Sum.inl) _
    (renamed held Sum.inl Δ keep (carrierRename ..))
    (renamed isHead Sum.inl Δ keep (atomRename' ..))
    (renamed rank Sum.inl Δ keep (rankIsRename ..))
    (renamed base Sum.inl Δ keep (baseOfRename ..))
    (renamed label Sum.inl Δ keep (atomRename' ..))
    (renamed extras Sum.inl Δ keep (extrasOfRename ..))
    kv hv below ?_ ?_ ?_ ?_
  · intro r' hr'
    exact lower r' hr' _ _ _ (wk kv) (wk hv) (wk av) hyp
  · intro β j Ω mb' keepΩ rank' base' edge'
    rw [typedComputableRename]
    have d := renamed (renamed ih2 Sum.inl Δ keep (descend2Rename ..)) j Ω keepΩ
      (descend2Rename ..)
    have t2 := descend2Apply _ _ _ _ _ _ _ r _ mb' d edge'
    exact theta2Apply _ _ _ _ _ _ _ r mb' _ t2
      (renamed kv j Ω keepΩ (carrierRename ..)) (renamed hv j Ω keepΩ (atomRename' ..))
      (renamed av j Ω keepΩ (argumentsRename ..)) rank' base'
  · intro β j Ω n' keepΩ rank' base' label'
    rw [typedComputableRename]
    have d := renamed (renamed ih3 Sum.inl Δ keep (labAllRename ..)) j Ω keepΩ
      (labAllRename ..)
    have t3 := labAllApply _ _ _ _ _ _ _ r _ n' d
    exact theta3Apply _ _ _ _ _ _ _ r _ n' _ t3
      (renamed kv j Ω keepΩ (carrierRename ..)) (renamed hv j Ω keepΩ (atomRename' ..))
      (renamed av j Ω keepΩ (argumentsRename ..)) rank' base' label'
  · intro β j Ω me' keepΩ rank' base' label' extras' edge'
    rw [typedComputableRename]
    have d := renamed (renamed ih4 Sum.inl Δ keep (descend4Rename ..)) j Ω keepΩ
      (descend4Rename ..)
    have t4 := descend4Apply _ _ _ _ _ _ _ true r _ _ _ me' d edge'
    exact theta4Apply _ _ _ _ _ _ _ true r _ _ me' _ t4
      (renamed kv j Ω keepΩ (carrierRename ..)) (renamed hv j Ω keepΩ (atomRename' ..))
      (renamed av j Ω keepΩ (argumentsRename ..)) rank' base' label' extras'

include rows hr lower in
/-- The induction hypothesis of (L), for either kind of label. -/
theorem smallerAny (top : Bool) {α : Type} {Γ : List (Formula α)} (x mb n me : OTerm α)
    (held : D A.presentation c Γ (carrierOn A c x))
    (isHead : D A.presentation c Γ (atom P.head x))
    (rank : D A.presentation c Γ (rankIs Q r x))
    (base : D A.presentation c Γ (baseOf Q x mb))
    (label : D A.presentation c Γ (lab Q top n x))
    (extras : D A.presentation c Γ (extrasOf Q x me))
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb))
    (ih3 : D A.presentation c Γ (lhyp A c P Q top r mb n))
    (ih4 : D A.presentation c Γ (ds4 A c P Q top r mb n me)) :
    D A.presentation c Γ (smallerOn A c P Q x) := by
  cases top
  · exact smallerFinite A c P Q N rows r hr lower x mb n me held isHead rank base label extras
      ih2 ih3 ih4
  · exact smallerOmega A c P Q N rows r hr lower x mb n me held isHead rank base label extras
      ih2 ih3 ih4

include rows hr lower in
/-- The step of the extras slice induction. -/
theorem extrasStep (top : Bool) {α : Type} {Γ : List (Formula α)} (mb n me : OTerm α)
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb))
    (ih3 : D A.presentation c Γ (lhyp A c P Q top r mb n))
    (ih4 : D A.presentation c Γ (ds4 A c P Q top r mb n me)) :
    D A.presentation c Γ (th4 A c P Q top r mb n me) := by
  refine blockIntro 1 _ _ ?_
  intro Δ keep G
  have kv := andL G
  have hv := andL (andR G)
  have av := andL (andR (andR G))
  have R := andR (andR (andR G))
  exact computableFromSmaller A c P Q N rows _ kv hv av
    (smallerAny A c P Q N rows r hr lower top _ (mb.relabel Sum.inl) (n.relabel Sum.inl)
      (me.relabel Sum.inl) kv hv (andL R) (andL (andR R)) (andL (andR (andR R)))
      (andR (andR (andR R)))
      (renamed ih2 Sum.inl Δ keep (descend2Rename ..))
      (renamed ih3 Sum.inl Δ keep (labHypRename ..))
      (renamed ih4 Sum.inl Δ keep (descend4Rename ..)))

include rows hr lower in
/-- The extras layer: slice induction on J of the extra multiset. -/
theorem extrasLayer (top : Bool) {α : Type} {Γ : List (Formula α)} (mb n me : OTerm α)
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb))
    (ih3 : D A.presentation c Γ (lhyp A c P Q top r mb n))
    (member : D A.presentation c Γ (membership true me)) :
    D A.presentation c Γ (th4 A c P Q top r mb n me) := by
  have prem : D A.presentation c
      (replacedBody (sliceBody A.presentation c true)
          (theta4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
            top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
            (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken)
      (theta4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
        top r (mb.relabel Sum.inl) (n.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
    have hH : D A.presentation c
        (replacedBody (sliceBody A.presentation c true)
            (theta4 A.presentation c (windowApp A) (chosenH A.probes W) P Q
              (K.map formulaType) top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
              (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken)
        (carrier A.presentation true c (.var (.inr 0) : OTerm (α ⊕ Fin 1)) ⊓
          descend4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
            top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
            (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
      rw [← theta4Shape A.presentation c (windowApp A) (chosenH A.probes W) P Q
        (K.map formulaType) top r mb n]
      exact hyp
    have keep : ∀ φ ∈ Γ, φ.relabel Sum.inl ∈
        (replacedBody (sliceBody A.presentation c true)
          (theta4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
            top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
            (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken) :=
      fun φ hφ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
    exact extrasStep A c P Q N rows r hr lower top _ _ _
      (renamed ih2 Sum.inl _ keep (descend2Rename ..))
      (renamed ih3 Sum.inl _ keep (labHypRename ..)) (andR hH)
  have ind := ID1Completion.InternalSliceInductionProof.actualInternalSliceInduction
    A.presentation c α Γ true
    (theta4 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
      top r (mb.relabel Sum.inl) (n.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1))) me
    prem
  have all := mp ind member
  rw [theta4Instance] at all
  exact all

include rows in
/-- The label invariant at the bound zero. -/
theorem labelZeroCase {α : Type} (Γ : List (Formula α)) (mb : OTerm α) :
    D A.presentation c Γ (th3 A c P Q r mb z) := by
  refine blockIntro 1 _ _ ?_
  intro Δ _ G
  have label := andR (andR (andR (andR (andR G))))
  rw [zRelabel] at label
  exact exfalso (rows.labelZero _ Δ _ label)

include rows hr lower in
/-- The label invariant passes from `n` to `n + 1`. -/
theorem labelStep {α : Type} {Γ : List (Formula α)} (mb n : OTerm α)
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb))
    (ih3 : D A.presentation c Γ (th3 A c P Q r mb n)) :
    D A.presentation c Γ (th3 A c P Q r mb (suc n)) := by
  refine blockIntro 1 _ _ ?_
  intro Δ keep G
  have kv := andL G
  have hv := andL (andR G)
  have av := andL (andR (andR G))
  have R := andR (andR (andR G))
  have label := andR (andR R)
  rw [sucRelabel] at label
  refine rows.extrasTotal (α ⊕ Fin 1) Δ _ _ kv hv ?_
  intro β j Ω me keepΩ extras
  rw [typedComputableRename]
  have ih2' := renamed (renamed ih2 Sum.inl Δ keep (descend2Rename ..)) j Ω keepΩ
    (descend2Rename ..)
  have ih3' := renamed (renamed ih3 Sum.inl Δ keep (theta3Rename ..)) j Ω keepΩ
    (theta3Rename ..)
  have kv' := renamed kv j Ω keepΩ (carrierRename ..)
  have hv' := renamed hv j Ω keepΩ (atomRename' ..)
  have av' := renamed av j Ω keepΩ (argumentsRename ..)
  have label' := renamed label j Ω keepΩ (labelSucRename ..)
  have member := rows.extrasAccessible β Ω _ me kv' hv' av' extras
  have t4 := extrasLayer A c P Q N rows r hr lower false _ _ me ih2' ih3' member
  exact theta4Apply _ _ _ _ _ _ _ false r _ _ me _ t4 kv' hv' av'
    (renamed (andL R) j Ω keepΩ (rankIsRename ..))
    (renamed (andL (andR R)) j Ω keepΩ (baseOfRename ..)) label' extras

include rows hr lower in
/-- The label layer: the label invariant at every finite bound, by natural induction in the
calculus. -/
theorem labelAll {α : Type} {Γ : List (Formula α)} (mb : OTerm α)
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb)) :
    D A.presentation c Γ (lall A c P Q r mb) := by
  have hz : D A.presentation c Γ
      (instantiate (theta3 A.presentation c (windowApp A) (chosenH A.probes W) P Q
        (K.map formulaType) r (mb.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1)))
        (emb z)) := by
    rw [theta3Zero]
    exact labelZeroCase A c P Q N rows r Γ mb
  have hs : D A.presentation c
      (theta3 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) r
          (mb.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1)) :: Γ.map weaken)
      (successorInstance (theta3 A.presentation c (windowApp A) (chosenH A.probes W) P Q
        (K.map formulaType) r (mb.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1)))) := by
    rw [theta3Succ]
    have keep : ∀ φ ∈ Γ, φ.relabel Sum.inl ∈
        (theta3 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType) r
          (mb.relabel Sum.inl) (.var (.inr 0) : OTerm (α ⊕ Fin 1)) :: Γ.map weaken) :=
      fun φ hφ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
    exact labelStep A c P Q N rows r hr lower _ _
      (renamed ih2 Sum.inl _ keep (descend2Rename ..)) hyp
  obtain ⟨hz⟩ := hz
  obtain ⟨hs⟩ := hs
  exact ⟨natInduction _ hz hs⟩

include rows hr lower in
/-- A constructor of rank `r` with base `mb`, given the base descent formula. -/
theorem baseCore {α : Type} {Γ : List (Formula α)} (x mb : OTerm α)
    (held : D A.presentation c Γ (carrierOn A c x))
    (isHead : D A.presentation c Γ (atom P.head x))
    (args : D A.presentation c Γ (argumentsOn A P x))
    (rank : D A.presentation c Γ (rankIs Q r x))
    (base : D A.presentation c Γ (baseOf Q x mb))
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb)) :
    D A.presentation c Γ (tcOn A x) := by
  have every := labelAll A c P Q N rows r hr lower mb ih2
  refine rows.labelCases α Γ x _ held isHead ?_ ?_
  · refine rows.extrasTotal α _ x _ (wk held) (wk isHead) ?_
    intro β j Ω me keepΩ extras
    rw [typedComputableRename]
    have keep0 : ∀ φ ∈ Γ, φ.relabel j ∈ Ω :=
      fun φ hφ => keepΩ φ (List.mem_cons_of_mem _ hφ)
    have om : D A.presentation c Ω (atom Q.omega (x.relabel j)) :=
      renamed (hyp : D A.presentation c (atom Q.omega x :: Γ) (atom Q.omega x)) j Ω keepΩ
        (atomRename' ..)
    have kv' := renamed held j Ω keep0 (carrierRename ..)
    have hv' := renamed isHead j Ω keep0 (atomRename' ..)
    have av' := renamed args j Ω keep0 (argumentsRename ..)
    have ih2' := renamed ih2 j Ω keep0 (descend2Rename ..)
    have every' : D A.presentation c Ω (lall A c P Q r (mb.relabel j)) :=
      renamed every j Ω keep0 (labAllRename ..)
    have member := rows.extrasAccessible β Ω _ me kv' hv' av' extras
    have t4 := extrasLayer A c P Q N rows r hr lower true (mb.relabel j) z me ih2' every'
      member
    exact theta4Apply _ _ _ _ _ _ _ true r _ _ me _ t4 kv' hv' av'
      (renamed rank j Ω keep0 (rankIsRename ..)) (renamed base j Ω keep0 (baseOfRename ..))
      om extras
  · intro β j Ω n keepΩ label
    rw [typedComputableRename]
    have every' : D A.presentation c Ω (lall A c P Q r (mb.relabel j)) :=
      renamed every j Ω keepΩ (labAllRename ..)
    have t3 := labAllApply _ _ _ _ _ _ _ r _ (suc n) every'
    exact theta3Apply _ _ _ _ _ _ _ r _ _ _ t3
      (renamed held j Ω keepΩ (carrierRename ..)) (renamed isHead j Ω keepΩ (atomRename' ..))
      (renamed args j Ω keepΩ (argumentsRename ..)) (renamed rank j Ω keepΩ (rankIsRename ..))
      (renamed base j Ω keepΩ (baseOfRename ..)) label

include rows hr lower in
/-- The step of the base slice induction. -/
theorem baseStep {α : Type} {Γ : List (Formula α)} (mb : OTerm α)
    (ih2 : D A.presentation c Γ (ds2 A c P Q r mb)) :
    D A.presentation c Γ (th2 A c P Q r mb) := by
  refine blockIntro 1 _ _ ?_
  intro Δ keep G
  exact baseCore A c P Q N rows r hr lower _ (mb.relabel Sum.inl) (andL G) (andL (andR G))
    (andL (andR (andR G))) (andL (andR (andR (andR G)))) (andR (andR (andR (andR G))))
    (renamed ih2 Sum.inl Δ keep (descend2Rename ..))

include rows hr lower in
/-- The base layer: slice induction on J of the base multiset. -/
theorem baseLayer {α : Type} {Γ : List (Formula α)} (mb : OTerm α)
    (member : D A.presentation c Γ (membership true mb)) :
    D A.presentation c Γ (th2 A c P Q r mb) := by
  have prem : D A.presentation c
      (replacedBody (sliceBody A.presentation c true)
          (theta2 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
            r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken)
      (theta2 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
        r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
    have hH : D A.presentation c
        (replacedBody (sliceBody A.presentation c true)
            (theta2 A.presentation c (windowApp A) (chosenH A.probes W) P Q
              (K.map formulaType) r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) :: Γ.map weaken)
        (carrier A.presentation true c (.var (.inr 0) : OTerm (α ⊕ Fin 1)) ⊓
          descend2 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
            r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
      rw [← theta2Shape A.presentation c (windowApp A) (chosenH A.probes W) P Q
        (K.map formulaType) r]
      exact hyp
    exact baseStep A c P Q N rows r hr lower _ (andR hH)
  have ind := ID1Completion.InternalSliceInductionProof.actualInternalSliceInduction
    A.presentation c α Γ true
    (theta2 A.presentation c (windowApp A) (chosenH A.probes W) P Q (K.map formulaType)
      r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) mb prem
  have all := mp ind member
  rw [theta2Instance] at all
  exact all

include rows hr lower in
/-- The fact at the rank `r`, given the fact at every smaller rank. -/
theorem rankStep : RankFact A c P Q r := by
  intro α Γ x held isHead args rank
  refine rows.baseTotal α Γ x _ held isHead ?_
  intro β j Ω mb keepΩ base
  rw [typedComputableRename]
  have kv' := renamed held j Ω keepΩ (carrierRename ..)
  have hv' := renamed isHead j Ω keepΩ (atomRename' ..)
  have av' := renamed args j Ω keepΩ (argumentsRename ..)
  have member := rows.baseAccessible β Ω _ mb kv' hv' av' base
  have t2 := baseLayer A c P Q N rows r hr lower mb member
  exact theta2Apply _ _ _ _ _ _ _ r mb _ t2 kv' hv' av'
    (renamed rank j Ω keepΩ (rankIsRename ..)) base

end Layers

/-- The fact at every head rank below the bound, by strong induction on the rank. -/
theorem rankAll (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) (rows : ConstructorRows A c P Q N) :
    ∀ r : Nat, r < N → RankFact A c P Q r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    exact rankStep A c P Q N rows r hr (fun r' hr' => ih r' hr' (Nat.lt_trans hr' hr))

theorem exact_ConstructorFactFromRows : ConstructorFactFromRows := by
  intro S K W A c P Q N rows τ hτ α Γ x held typed isHead args
  refine rows.rankTotal α Γ x _ held isHead ?_
  intro r hr
  have tc : D A.presentation c (rankIs Q r x :: Γ) (tcOn A x) :=
    rankAll A c P Q N rows r hr α _ x (wk held) (wk isHead) (wk args) hyp
  have row := conjunctionElim _ tc _
    (List.mem_map.mpr ⟨formulaType τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, rfl⟩)
  exact mp row (wk typed)

#print axioms exact_ConstructorFactFromRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionProofV2
