module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenBodyProof

/-! Open frame validation for frozen target SHA-256
`57de4ad15c26f08a07ae8723287c4f8d3c137b263d64e6e30d46abcbee052622`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport projectionValue programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverHeaderFieldsSelectorsProof (selectorCases)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeOpenBodyProof (readPackedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (packedArity)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstanceBoundary)
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_FramePushZero exact_FramePushPositive exact_StackFrameReads)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
  (frameOn framePush frameSource frameTerm previousSource suppliedContext)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private structure Checks (B : Positive (Fin 1)) (Γ : List (Formula α))
    (scalar cv : Program 1) (xs : Fin 4 → OTerm α) : Prop where
  raw : G B Γ framePush (suc z) xs
  arg : G B Γ (frameOn scalar 1) (suc z) xs
  form : G B Γ previousFrameCheck (suc z) xs
  ctx : G B Γ (previousContextCheck cv) (suc z) xs

private theorem opened (scalar cv : Program 1) (xs : Fin 4 → OTerm α)
    (held : G B Γ (validatedPush scalar cv) (suc z) xs) :
    Checks B Γ scalar cv xs := by
  obtain ⟨outer⟩ := conjunctionRecover framePush
    (conjunction (frameOn scalar 1) (conjunction previousFrameCheck (previousContextCheck cv))) xs held
  obtain ⟨inner⟩ := conjunctionRecover (frameOn scalar 1)
    (conjunction previousFrameCheck (previousContextCheck cv)) xs ⟨Derivation.conjunctionRight outer⟩
  obtain ⟨previous⟩ := conjunctionRecover previousFrameCheck (previousContextCheck cv) xs
    ⟨Derivation.conjunctionRight inner⟩
  exact ⟨⟨Derivation.conjunctionLeft outer⟩,⟨Derivation.conjunctionLeft inner⟩,
    ⟨Derivation.conjunctionLeft previous⟩,⟨Derivation.conjunctionRight previous⟩⟩

private theorem checked (scalar cv : Program 1) (xs : Fin 4 → OTerm α)
    (held : Checks B Γ scalar cv xs) :
    G B Γ (validatedPush scalar cv) (suc z) xs :=
  conjunctionAccept framePush _ xs held.raw (conjunctionAccept (frameOn scalar 1)
    _ xs held.arg (conjunctionAccept previousFrameCheck (previousContextCheck cv) xs held.form held.ctx))

private theorem wire (p : Program 1) (i : Fin 4) (out : OTerm α) (xs : Fin 4 → OTerm α) :
    G B Γ (frameOn p i) out xs ↔ G B Γ p out ![xs i] := by
  have read : ∀ j : Fin 1, G B Γ (.projection i) ((![xs i] : Fin 1 → OTerm α) j) xs := by
    intro j
    obtain rfl := Fin.eq_zero j
    exact projectionValue i xs
  exact ⟨fun h => compositionRecover p _ out xs ![xs i] h read,
    fun h => compositionValue p _ out xs ![xs i] h read⟩

private theorem knownContext (cv : Program 1) (old : OTerm α) (xs : Fin 4 → OTerm α)
    (before : G B Γ previousSource old xs) :
    G B Γ (previousContextCheck cv) (suc z) xs ↔ G B Γ cv (suc z) ![old] := by
  have read : ∀ j : Fin 1, G B Γ previousSource ((![old] : Fin 1 → OTerm α) j) xs := by
    intro j
    obtain rfl := Fin.eq_zero j
    exact before
  exact ⟨fun h => compositionRecover cv _ (suc z) xs ![old] h read,
    fun h => compositionValue cv _ (suc z) xs ![old] h read⟩

private theorem zeroSource (ty u s dst : OTerm α)
    (ctx : G B Γ rawContext dst ![u]) :
    G B Γ previousSource dst ![ty,u,z,s] :=
  zeroBranchIntro (.projection 2) suppliedContext (frameOn frameSource 2) dst ![ty,u,z,s]
    (projectionValue 2 _) ((wire rawContext 1 dst ![ty,u,z,s]).mpr ctx)

private theorem positiveSource (ty u s src dst bare : OTerm α) :
    G B Γ previousSource src ![ty,u,frameTerm src dst bare,s] := by
  let e := frameTerm src dst bare
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  exact successorBranchIntro (.projection 2) suppliedContext (frameOn frameSource 2) src _ xs
    (projectionValue 2 xs) ((wire frameSource 2 src xs).mpr (exact_StackFrameReads B α Γ src dst bare).1)

private theorem movePush {β : Type} (scalar cv : Program 1) (ty u e s : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : G B Γ (validatedPush scalar cv) (suc z) ![ty,u,e,s]) :
    G B Δ (validatedPush scalar cv) (suc z) ![ty.relabel j,u.relabel j,e.relabel j,s.relabel j] := by
  simpa only [programRename,quadInputsRename,sucRelabel,zRelabel] using renameInto held j Δ keep

private theorem switchOld (p : Program 4) (ty u e old s : OTerm α)
    (same : D B Γ (eqn e old)) (held : G B Γ p (suc z) ![ty,u,e,s]) :
    G B Γ p (suc z) ![ty,u,old,s] := by
  apply inputsTransport p (suc z) ![ty,u,e,s] ![ty,u,old,s] _ held
  intro i
  exact Fin.cases (show D B Γ (eqn ty ty) from ⟨refl ty⟩)
    (Fin.cases (show D B Γ (eqn u u) from ⟨refl u⟩)
      (Fin.cases same (Fin.cases (show D B Γ (eqn s s) from ⟨refl s⟩) (fun k => Fin.elim0 k)))) i

private theorem previousCases (ty u e s : OTerm α) (goal : Formula α)
    (held : G B Γ previousFrameCheck (suc z) ![ty,u,e,s])
    (zero : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (eqn (e.relabel j) z) →
      D B Δ (goal.relabel j))
    (positive : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (src dst bare : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (eqn (e.relabel j) (frameTerm src dst bare)) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply optionGraphCases (.projection 0) ![e] goal
  · intro β j Δ retain found
    rw [unaryInputsRename] at found
    exact zero β j Δ retain (valueUnique (.projection 0) (e.relabel j) z ![e.relabel j]
      (projectionValue 0 _) found)
  · intro β j Δ prior retain found
    rw [unaryInputsRename] at found
    let v := e.relabel j
    let xs : Fin 4 → OTerm β := ![ty.relabel j,u.relabel j,v,s.relabel j]
    have same := valueUnique (.projection 0) v (suc prior) ![v] (projectionValue 0 _) found
    have check := renameInto held j Δ retain
    simp only [programRename,quadInputsRename,sucRelabel,zRelabel] at check
    have present := outputTransport (.projection 2) v (suc prior) xs same (projectionValue 2 xs)
    have accepted := successorBranchElim (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) prior xs present check
    have arity := (wire (exactBody 3) 2 (suc z) xs).mp accepted
    apply selectorCases B 3 β Δ v (.projection 0) (goal.relabel j)
    intro γ k Ξ fields keep length reports
    rcases fields with _ | ⟨src,_ | ⟨dst,_ | ⟨bare,_ | ⟨last,rest⟩⟩⟩⟩ <;> simp at length
    let v' := v.relabel k
    have test := renameInto arity k Ξ keep
    simp only [unaryRename,sucRelabel,zRelabel] at test
    have here : G B Ξ (.projection 0) v' ![v'] := projectionValue 0 _
    have read := readPackedBody B 3 γ Ξ v' (.projection 0) [src,dst,bare] rfl
      (makeUnary (exactBody 3) (.projection 0) (suc z) v' v' test here) reports
    have shape : D B Ξ (eqn (e.relabel (k ∘ j)) (frameTerm src dst bare)) := by
      simpa only [v',v,Term.relabel_relabel] using
        valueUnique (.projection 0) v' (frameTerm src dst bare) ![v'] here read
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ξ := by
      rw [← formulaRelabelComposition j k f]
      exact keep _ (retain f hf)
    rw [formulaRelabelComposition j k goal]
    exact positive γ (k ∘ j) Ξ src dst bare both shape

theorem exact_ValidatedStackBoundary : ValidatedStackBoundary := by
  intro S K W A c seed head argument
  obtain ⟨f,b,i,e⟩ := exact_FrameInstanceBoundary S K W A c seed head argument
  exact ⟨f,b,i,e⟩

theorem exact_ValidatedPushCanonical : ValidatedPushCanonical := by
  intro scalar cv B α Γ ty u e s goal held zero positive
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  have fields := opened scalar cv xs held
  obtain ⟨rawChecks⟩ := conjunctionRecover (frameOn addressGood 1) _ xs fields.raw
  have valid : G B Γ addressGood (suc z) ![u] :=
    (wire addressGood 1 (suc z) xs).mp ⟨Derivation.conjunctionLeft rawChecks⟩
  apply exact_OpenCoverHeaderFields 3 3 B α Γ u goal valid
  intro β j Δ values retain size report _
  rcases values with _ | ⟨dst,_ | ⟨ut,_ | ⟨raw,_ | ⟨last,rest⟩⟩⟩⟩ <;> simp at size
  let t := ty.relabel j
  let a := u.relabel j
  let v := e.relabel j
  let out := s.relabel j
  let tape : Fin 4 → OTerm β := ![t,a,v,out]
  have h := movePush scalar cv ty u e s j Δ retain held
  have good := renameInto valid j Δ retain
  simp only [unaryRename,sucRelabel,zRelabel] at good
  obtain ⟨context⟩ := (show G B Δ rawContext dst ![a] from report.1)
  obtain ⟨typeRun⟩ := (show G B Δ rawResult ut ![a] from report.2.1)
  obtain ⟨key⟩ := (show G B Δ rawLeast raw ![a] from report.2.2.1)
  obtain ⟨good⟩ := good
  have addr : D B Δ (addressReport a dst ut raw) := ⟨Derivation.conjunctionIntroduction good
    (Derivation.conjunctionIntroduction context (Derivation.conjunctionIntroduction typeRun key))⟩
  have frameCheck := (opened scalar cv tape h).form
  apply previousCases t a v out (goal.relabel j) frameCheck
  · intro γ k Ξ keep same
    let m := k ∘ j
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition j k f]
      exact keep _ (retain f hf)
    have same' : D B Ξ (eqn (e.relabel m) z) := by simpa only [v,m,Term.relabel_relabel] using same
    let p := ty.relabel m
    let q := u.relabel m
    let r := s.relabel m
    let dst' := dst.relabel k
    let ut' := ut.relabel k
    let ys : Fin 4 → OTerm γ := ![p,q,z,r]
    have moved := movePush scalar cv ty u e s m Ξ both held
    have ready := opened scalar cv ys (switchOld (validatedPush scalar cv) p q _ z r same' moved)
    have ad := renameInto addr k Ξ keep
    simp only [addressReportRename,a,m,Term.relabel_relabel] at ad
    obtain ⟨ad'⟩ := ad
    let cRun := Derivation.conjunctionLeft (Derivation.conjunctionRight ad')
    let tRun := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad'))
    obtain ⟨_,typed,result⟩ := (exact_FramePushZero B γ Ξ p q r dst' ut' ⟨cRun⟩ ⟨tRun⟩).mp ready.raw
    have cvRun := (knownContext cv dst' ys (zeroSource p q r dst' ⟨cRun⟩)).mp ready.ctx
    rw [formulaRelabelComposition j k goal]
    exact zero γ m Ξ dst' ut' (raw.relabel k) both ((wire scalar 1 (suc z) ys).mp ready.arg)
      cvRun ad typed same' result
  · intro γ k Ξ src oldTo bare keep same
    let m := k ∘ j
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition j k f]
      exact keep _ (retain f hf)
    have same' : D B Ξ (eqn (e.relabel m) (frameTerm src oldTo bare)) := by
      simpa only [v,m,Term.relabel_relabel] using same
    let p := ty.relabel m
    let q := u.relabel m
    let r := s.relabel m
    let dst' := dst.relabel k
    let ut' := ut.relabel k
    let old := frameTerm src oldTo bare
    let ys : Fin 4 → OTerm γ := ![p,q,old,r]
    have moved := movePush scalar cv ty u e s m Ξ both held
    have ready := opened scalar cv ys (switchOld (validatedPush scalar cv) p q _ old r same' moved)
    have ad := renameInto addr k Ξ keep
    simp only [addressReportRename,a,m,Term.relabel_relabel] at ad
    obtain ⟨ad'⟩ := ad
    let cRun := Derivation.conjunctionLeft (Derivation.conjunctionRight ad')
    let tRun := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad'))
    obtain ⟨_,typed,sameDst,result⟩ :=
      (exact_FramePushPositive B γ Ξ p q r dst' ut' src oldTo bare ⟨cRun⟩ ⟨tRun⟩).mp ready.raw
    have cvRun := (knownContext cv src ys (positiveSource p q r src oldTo bare)).mp ready.ctx
    rw [formulaRelabelComposition j k goal]
    exact positive γ m Ξ src dst' oldTo bare ut' (raw.relabel k) both ((wire scalar 1 (suc z) ys).mp ready.arg)
      cvRun ad typed sameDst same' result

theorem exact_ValidatedPushZero : ValidatedPushZero := by
  intro scalar cv B α Γ ty u dst raw arg ctx addr
  let s := frameTerm (rawCons ty dst) dst (rawCons (rawCons ty u) z)
  let xs : Fin 4 → OTerm α := ![ty,u,z,s]
  obtain ⟨ad⟩ := addr
  let c := Derivation.conjunctionLeft (Derivation.conjunctionRight ad)
  let t := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad))
  have base := (exact_FramePushZero B α Γ ty u s dst ty ⟨c⟩ ⟨t⟩).mpr
    ⟨⟨Derivation.conjunctionLeft ad⟩,⟨refl ty⟩,⟨refl s⟩⟩
  have syntax : G B Γ previousFrameCheck (suc z) xs :=
    zeroBranchIntro (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) xs (projectionValue 2 xs) (oneConstantValue xs)
  exact checked scalar cv xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntax,
    (knownContext cv dst xs (zeroSource ty u s dst ⟨c⟩)).mpr ctx⟩

theorem exact_ValidatedPushPositive : ValidatedPushPositive := by
  intro scalar cv B α Γ ty u src dst bare raw arg ctx addr
  let e := frameTerm src dst bare
  let s := frameTerm (rawCons ty src) dst (rawCons (rawCons ty u) bare)
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  obtain ⟨ad⟩ := addr
  let c := Derivation.conjunctionLeft (Derivation.conjunctionRight ad)
  let t := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad))
  have base := (exact_FramePushPositive B α Γ ty u s dst ty src dst bare ⟨c⟩ ⟨t⟩).mpr
    ⟨⟨Derivation.conjunctionLeft ad⟩,⟨refl ty⟩,⟨refl dst⟩,⟨refl s⟩⟩
  have shape : G B Γ (exactBody 3) (suc z) ![e] := packedArity [src,dst,bare]
  have syntax : G B Γ previousFrameCheck (suc z) xs :=
    successorBranchIntro (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) _ xs (projectionValue 2 xs) ((wire (exactBody 3) 2 (suc z) xs).mpr shape)
  exact checked scalar cv xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntax,
    (knownContext cv src xs (positiveSource ty u s src dst bare)).mpr ctx⟩

#print axioms exact_ValidatedStackBoundary
#print axioms exact_ValidatedPushCanonical
#print axioms exact_ValidatedPushZero
#print axioms exact_ValidatedPushPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushProofV1
