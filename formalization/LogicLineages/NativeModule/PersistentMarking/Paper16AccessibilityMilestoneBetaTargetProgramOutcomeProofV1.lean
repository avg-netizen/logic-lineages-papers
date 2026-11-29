module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHopProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSharedAuxiliaryShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneApplicationResultProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaAddressProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectPhysicalReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalAccessibilityRulesProof (edgeIntroduction)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D direct)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalLiteralDirectPhysicalReportProof (exact_OpenDirectPhysicalReportCases)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop JoinedAt)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (edgeRename')
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (carrierRename typedRename)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaAddressProof
  (exact_OpenInstalledBetaDirectTypeField exact_OpenInstalledCarrierRequestedType)
open Paper16AccessibilityMilestoneApplicationResultProofV2 (exact_ApplicationResultTyped)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
open Paper16AccessibilityMilestoneBetaTargetProgramOutcomeTargetsV1

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem directFromGraph (A : InstalledWindow S K W) (c : Nat)
    {α : Type} {Γ : List (Formula α)} (t hd w : OTerm α)
    (checked : D A.presentation c Γ (programGraph (windowHop A) (suc z) ![t,hd,w])) :
    D A.presentation c Γ (direct A.presentation (windowHop A) c t w) := by
  have acceptsHop : D A.presentation c Γ (accepts (windowHop A) t hd w) := by
    unfold programGraph accepts at *
    exact checked
  have certified := (exact_CertificateRules A.scalar (jRaw A.scalar) (windowHop A)
    (dCore A.scalar A.path permutation) false c (sourceBody A.presentation c)
    α Γ t w hd).2 acceptsHop
  exact edgeIntroduction certified

theorem exact_BetaTargetPhysicalCertificate (A : InstalledWindow S K W) (U : Program 2) (c : Nat) :
    PhysicalCertificateRows A U c := by
  intro α Γ x u w goal held use
  let p := windowApp A
  let h := windowHop A
  let L := A.least
  let B := sourceBody A.presentation c
  let xs : Fin 3 → OTerm α := ![x,u,w]
  apply programCases (Gamma := Γ) (applicationAddress L) xs goal
  intro β j Δ t keep picked
  let x₁ := x.relabel j
  let u₁ := u.relabel j
  let w₁ := w.relabel j
  let ys : Fin 3 → OTerm β := ![x₁,u₁,w₁]
  have picked₁ : Nonempty (Derivation B Δ (programGraph (applicationAddress L) t ys)) := by
    simpa only [xs,ys,x₁,u₁,w₁,tripleInputsRename] using picked
  have moved := renameInto held j Δ keep
  simp only [betaTarget,programRename,tripleInputsRename,sucRelabel,zRelabel] at moved
  obtain ⟨runs⟩ := conjunctionRecover (applicationCheck p L) (hopCheck h L U) ys moved
  have runApp : Nonempty (Derivation B Δ (programGraph p (suc z) ![x₁,u₁,t])) := by
    apply compositionRecover p ![.projection 0,.projection 1,applicationAddress L]
      (suc z) ys ![x₁,u₁,t] ⟨Derivation.conjunctionLeft runs⟩
    intro i
    exact Fin.cases (projectionValue 0 ys) (Fin.cases (projectionValue 1 ys)
      (Fin.cases picked₁ (fun q => Fin.elim0 q))) i
  have runHop : Nonempty (Derivation B Δ (programGraph (hopCheck h L U) (suc z) ys)) :=
    ⟨Derivation.conjunctionRight runs⟩
  apply programCases (Gamma := Δ) (betaCertificate U) ys (goal.relabel j)
  intro γ n Θ hd stay checked
  let m := n ∘ j
  let zs : Fin 3 → OTerm γ := ![x₁.relabel n,u₁.relabel n,w₁.relabel n]
  have keepM (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f hf)
  have cert : Nonempty (Derivation B Θ (programGraph (betaCertificate U) hd zs)) := by
    simpa only [ys,zs,tripleInputsRename] using checked
  have addr₁ : Nonempty (Derivation B Θ (programGraph (applicationAddress L) (t.relabel n) zs)) := by
    simpa only [ys,zs,programRename,tripleInputsRename] using renameInto picked₁ n Θ stay
  have hop₁ : Nonempty (Derivation B Θ (programGraph (hopCheck h L U) (suc z) zs)) := by
    simpa only [ys,zs,programRename,tripleInputsRename,sucRelabel,zRelabel] using
      renameInto runHop n Θ stay
  have hopGraph : Nonempty
      (Derivation B Θ (programGraph h (suc z) ![t.relabel n,hd,w₁.relabel n])) := by
    apply compositionRecover h ![applicationAddress L,betaCertificate U,.projection 2]
      (suc z) zs ![t.relabel n,hd,w₁.relabel n] hop₁
    intro i
    exact Fin.cases addr₁ (Fin.cases cert (Fin.cases (projectionValue 2 zs)
      (fun q => Fin.elim0 q))) i
  have app : D A.presentation c Θ
      (accepts p (x.relabel m) (u.relabel m) (t.relabel n)) := by
    rw [exact_OriginalApplicationAcceptedGraph]
    simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel,x₁,u₁,m,
      Term.relabel_relabel] using renameInto runApp n Θ stay
  have step := directFromGraph A c (t.relabel n) hd (w₁.relabel n) hopGraph
  have done := use γ m Θ (t.relabel n) hd keepM app
    (by simpa only [w₁,m,Term.relabel_relabel] using step)
    (by simpa only [zs,x₁,u₁,w₁,m,Term.relabel_relabel] using cert)
    (by simpa only [w₁,m,Term.relabel_relabel] using hopGraph)
  simpa only [m,formulaRelabelComposition] using done

open PositiveArithmeticOperators
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalControlGraphSupportProof (equalEqn valueUnique)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary hopCodeTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof (inputsRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (alignSource renameAddress)
open NumberedWindowInternalLiteralAddressedChildReportsProof (hop)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralBetaLeafShapeProof (exact_OpenInstalledBetaLeafShape)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow exact_OpenAlignedBetaRow)
open NumberedWindowInternalLiteralSharedAuxiliaryShapeProof (exact_OpenStrictSharedAuxiliaryShape)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramRootProofV2 (exact_LiteralBetaRootLeaf)
open Paper16AccessibilityMilestoneBetaTargetProgramTapeProofV2 (exact_BetaTargetCertificateTape)
open Paper16AccessibilityMilestoneBetaTargetProgramHopProofV2 (exact_LiteralHopCalls)

private theorem keepsCompose {α β γ : Type} {Γ : List (Formula α)}
    {Δ : List (Formula β)} {Θ : List (Formula γ)} {j : α → β} {n : β → γ}
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (stay : ∀ f ∈ Δ, f.relabel n ∈ Θ) :
    ∀ f ∈ Γ, f.relabel (n ∘ j) ∈ Θ := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem acceptsRename {α β : Type} (p : Program 3) (x u t : OTerm α) (j : α → β) :
    (accepts p x u t).relabel j = accepts p (x.relabel j) (u.relabel j) (t.relabel j) := by
  simp only [exact_OriginalApplicationAcceptedGraph,programRename,tripleInputsRename,sucRelabel,zRelabel]

private theorem directRename (A : InstalledWindow S K W) (c : Nat)
    {α β : Type} (t w : OTerm α) (j : α → β) :
    (direct A.presentation (windowHop A) c t w).relabel j =
      direct A.presentation (windowHop A) c (t.relabel j) (w.relabel j) := by
  simp only [direct,edgeRename']

private theorem hopCertificateTransport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (H : Program 3) (t hd literal w : OTerm α)
    (eq : Nonempty (Derivation B Γ (eqn hd literal)))
    (held : Nonempty (Derivation B Γ (programGraph H (suc z) ![t,hd,w]))) :
    Nonempty (Derivation B Γ (programGraph H (suc z) ![t,literal,w])) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 3 Γ (OrdinaryArithmetic.graphFormula H)
    (suc z) ![t,hd,w] ![t,literal,w] _ held
  intro i
  rw [onEquality]
  exact Fin.cases (show Nonempty (Derivation B Γ (eqn t t)) from ⟨refl t⟩)
    (Fin.cases eq (Fin.cases (show Nonempty (Derivation B Γ (eqn w w)) from ⟨refl w⟩)
      (fun k => Fin.elim0 k))) i

private theorem alignedFromHop (A : InstalledWindow S K W) (s : Settings)
    (C AW L₀ : Program 3) (U rawBase base : Program 2) (leaf : Nat → Program 3)
    (other : Program 3) (rawT V T : Program 1)
    (rawEq : A.raw = guardedRaw (strictDualRaw C s (withBetaLeaf V U leaf) other rawBase base rawT V T))
    (leastEq : A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)))
    (scalarEq : A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard AW A.least) (finiteCodes W))
    (c : Nat) {α : Type} {Γ : List (Formula α)}
    (x u t w ctx result dom cod fn arg sc st before after r : OTerm α) (goal : Formula α)
    (left : D A.presentation c Γ (unary A.scalar (suc z) x))
    (right : D A.presentation c Γ (unary A.scalar (suc z) u))
    (parsed : D A.presentation c Γ (parsedApplicationInputs x u ctx result dom cod fn arg))
    (scope : D A.presentation c Γ (eqn sc ctx))
    (source : D A.presentation c Γ (addressReport t sc st before))
    (target : D A.presentation c Γ (addressReport w sc st after))
    (step : D A.presentation c Γ (programGraph (windowHop A) (suc z)
      ![t,hopCodeTerm after (auxiliaryTerm dom cod fn arg) (rootWitnessTerm betaPayload) r,w]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (d e f a bind body : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      AlignedBetaRow L₀ A.least U (sourceBody A.presentation c) Δ
        (ctx.relabel j) (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j)
        (sc.relabel j) (st.relabel j) (after.relabel j) ((auxiliaryTerm dom cod fn arg).relabel j)
        (r.relabel j) d e f a bind body (w.relabel j) →
      D A.presentation c Δ (goal.relabel j)) : D A.presentation c Γ goal := by
  let B := sourceBody A.presentation c
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  let q := auxiliaryTerm dom cod fn arg
  let wit : OTerm α := rootWitnessTerm betaPayload
  obtain ⟨run⟩ := exact_LiteralHopCalls A.contextGuard A.typeGuard R A.least B α Γ
    t w sc st before after q wit r source target step
  let calls := Derivation.conjunctionRight run
  let selected := Derivation.conjunctionRight calls
  have parent : D A.presentation c Γ (programGraph A.least (suc before) ![sc,st,q]) :=
    ⟨Derivation.conjunctionLeft selected⟩
  have resultLeast : D A.presentation c Γ (programGraph A.least (suc after) ![sc,st,r]) :=
    ⟨Derivation.conjunctionRight selected⟩
  have originalParent := parent
  rw [leastEq] at originalParent
  have aux := exact_OpenStrictSharedAuxiliaryShape L₀ sc st dom cod fn arg q betaPayload r before
    originalParent originalParent
  have rawCall : D A.presentation c Γ (programGraph R (suc z) ![sc,st,q,wit,r]) :=
    ⟨Derivation.conjunctionLeft calls⟩
  unfold R at rawCall
  rw [rawEq] at rawCall
  have rootLeaf := exact_LiteralBetaRootLeaf C s U rawBase base leaf other rawT V T A.scalar
    A.contextGuard A.typeGuard A.least B α Γ sc st q r aux rawCall
  apply exact_OpenInstalledBetaLeafShape V U leaf q betaPayload r goal rootLeaf
  intro β j Δ d e f a bind body keep rawSource shape binder singleton
  let I := finiteScalar
    (addressScalar A.contextGuard A.typeGuard AW (guardedLeast (headerLeast (fullAuxiliaryDecorator L₀))))
    (finiteCodes W)
  have scalar : A.scalar = I := by simpa only [I,leastEq] using scalarEq
  have xChecked := renameInto left j Δ keep
  have uChecked := renameInto right j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel,scalar] at xChecked uChecked
  have fields := renameInto parsed j Δ keep
  rw [inputsRename] at fields
  have cEq := renameInto scope j Δ keep
  rw [eqnRelabel] at cEq
  have old := renameInto parent j Δ keep
  have new := renameInto resultLeast j Δ keep
  simp only [q,programRename,tripleInputsRename,sucRelabel,auxiliaryRename,leastEq] at old
  simp only [programRename,tripleInputsRename,sucRelabel,leastEq] at new
  have sourceParts := rawSource
  simp only [q,auxiliaryRename] at sourceParts
  have addressed := renameInto target j Δ keep
  rw [addressReportRename] at addressed
  have row := exact_OpenAlignedBetaRow A.contextGuard A.typeGuard AW L₀ U (finiteCodes W)
    (x.relabel j) (u.relabel j) (w.relabel j) (ctx.relabel j) (result.relabel j) (dom.relabel j)
    (cod.relabel j) (fn.relabel j) (arg.relabel j) (sc.relabel j) (st.relabel j)
    (before.relabel j) (after.relabel j)
    (auxiliaryTerm (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j))
    (r.relabel j) d e f a bind body xChecked uChecked fields cEq old old sourceParts
    shape binder singleton new addressed
  apply use β j Δ d e f a bind body keep
  simpa only [leastEq,auxiliaryRename] using row

theorem exact_BetaTargetOutcomeOnLiteralWindow : TargetOutcomeOnLiteralWindow := by
  intro S K W A s C AW L₀ U rawBase base leaf other rawT V T rawEq leastEq scalarEq
    c σ τ α Γ x u w goal _ _ _ held use
  let B := sourceBody A.presentation c
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  apply exact_BetaTargetPhysicalCertificate A U c α Γ x u w goal held
  intro β j Δ t hd keep app step tape physical
  have appGraph : Nonempty (Derivation B Δ
      (programGraph (windowApp A) (suc z) ![x.relabel j,u.relabel j,t])) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact app
  apply exact_OpenLiteralApplicationRows A.scalar A.least (x.relabel j) (u.relabel j) t
    (goal.relabel j) appGraph
  intro γ n Θ ctx result dom cod fn arg selected stay xOK uOK parsed _ emitted
  let m := n ∘ j
  have movedStep : D A.presentation c Θ
      (direct A.presentation (windowHop A) c (t.relabel n) (w.relabel m)) := by
    simpa only [directRename,m,Term.relabel_relabel,Function.comp_assoc] using renameInto step n Θ stay
  have reported : D A.presentation c Θ ((goal.relabel j).relabel n) := by
    apply exact_OpenDirectPhysicalReportCases A.scalar A.contextGuard A.typeGuard R A.least c
      (t.relabel n) (w.relabel m) ((goal.relabel j).relabel n) movedStep
    intro δ l Ξ _ sc st before after retain src dst _ _ _
    change D A.presentation c Ξ (addressReport ((t.relabel n).relabel l) sc st before) at src
    change D A.presentation c Ξ (addressReport ((w.relabel m).relabel l) sc st after) at dst
    let p := l ∘ m
    let xs : Fin 3 → OTerm δ := ![x.relabel p,u.relabel p,w.relabel p]
    have next : D A.presentation c Ξ (((goal.relabel j).relabel n).relabel l) := by
      apply programCases (Gamma := Ξ) (rawInstance U) xs (((goal.relabel j).relabel n).relabel l)
      intro ε a Φ r saved picked
      let k := a ∘ p
      let g := a ∘ l
      let h := g ∘ n
      have throughΘ := keepsCompose retain saved
      have throughΔ := keepsCompose stay throughΘ
      have throughΓ := keepsCompose keep throughΔ
      have xHeld : D A.presentation c Φ (unary A.scalar (suc z) (x.relabel k)) := by
        simpa only [unaryRename,sucRelabel,zRelabel,k,p,m,g,Term.relabel_relabel,Function.comp_assoc] using
          renameInto xOK g Φ throughΘ
      have uHeld : D A.presentation c Φ (unary A.scalar (suc z) (u.relabel k)) := by
        simpa only [unaryRename,sucRelabel,zRelabel,k,p,m,g,Term.relabel_relabel,Function.comp_assoc] using
          renameInto uOK g Φ throughΘ
      have parsedNow : D A.presentation c Φ
          (parsedApplicationInputs (x.relabel k) (u.relabel k) (ctx.relabel g)
            (result.relabel g) (dom.relabel g) (cod.relabel g) (fn.relabel g) (arg.relabel g)) := by
        simpa only [inputsRename,k,p,m,g,Term.relabel_relabel,Function.comp_assoc] using renameInto parsed g Φ throughΘ
      have srcNow : D A.presentation c Φ
          (addressReport (t.relabel h) (sc.relabel a) (st.relabel a) (before.relabel a)) := by
        simpa only [addressReportRename,h,g,Term.relabel_relabel,Function.comp_assoc] using renameInto src a Φ saved
      have dstNow : D A.presentation c Φ
          (addressReport (w.relabel k) (sc.relabel a) (st.relabel a) (after.relabel a)) := by
        simpa only [addressReportRename,k,p,Term.relabel_relabel,Function.comp_assoc] using renameInto dst a Φ saved
      have emittedNow : D A.presentation c Φ
          (eqn (t.relabel h) (addressTerm (ctx.relabel g) (cod.relabel g) (selected.relabel g))) := by
        simpa only [eqnRelabel,renameAddress,h,Term.relabel_relabel,Function.comp_assoc] using
          renameInto emitted g Φ throughΘ
      obtain ⟨scope,_,_⟩ := alignSource (t.relabel h) (ctx.relabel g) (cod.relabel g) (selected.relabel g)
        (sc.relabel a) (st.relabel a) (before.relabel a) emittedNow srcNow
      have computed : D A.presentation c Φ
          (programGraph (rawInstance U) r ![x.relabel k,u.relabel k,w.relabel k]) := by
        simpa only [xs,tripleInputsRename,k,Term.relabel_relabel,Function.comp_assoc] using picked
      let q := auxiliaryTerm (dom.relabel g) (cod.relabel g) (fn.relabel g) (arg.relabel g)
      let literal := hopCodeTerm (after.relabel a) q (rootWitnessTerm betaPayload) r
      have literalGraph : D A.presentation c Φ
          (programGraph (betaCertificate U) literal ![x.relabel k,u.relabel k,w.relabel k]) :=
        exact_BetaTargetCertificateTape U B ε Φ (x.relabel k) (u.relabel k) (w.relabel k)
          (ctx.relabel g) (result.relabel g) (dom.relabel g) (cod.relabel g) (fn.relabel g) (arg.relabel g)
          (sc.relabel a) (st.relabel a) (after.relabel a) r parsedNow dstNow computed
      have originalGraph : D A.presentation c Φ
          (programGraph (betaCertificate U) (hd.relabel h) ![x.relabel k,u.relabel k,w.relabel k]) := by
        simpa only [programRename,tripleInputsRename,k,p,m,h,g,Term.relabel_relabel,Function.comp_assoc] using
          renameInto tape h Φ throughΔ
      have certEq := valueUnique (betaCertificate U) (hd.relabel h) literal
        ![x.relabel k,u.relabel k,w.relabel k] originalGraph literalGraph
      have seen : D A.presentation c Φ
          (programGraph (windowHop A) (suc z) ![t.relabel h,hd.relabel h,w.relabel k]) := by
        simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel,k,p,m,h,g,
          Term.relabel_relabel,Function.comp_assoc] using renameInto physical h Φ throughΔ
      have known := hopCertificateTransport (windowHop A) (t.relabel h) (hd.relabel h)
        literal (w.relabel k) certEq seen
      have appNow : D A.presentation c Φ
          (accepts (windowApp A) (x.relabel k) (u.relabel k) (t.relabel h)) := by
        simpa only [acceptsRename,k,p,m,h,g,Term.relabel_relabel,Function.comp_assoc] using
          renameInto app h Φ throughΔ
      have stepNow := directFromGraph A c (t.relabel h) literal (w.relabel k) known
      have done : D A.presentation c Φ (goal.relabel k) := by
        apply alignedFromHop A s C AW L₀ U rawBase base leaf other rawT V T rawEq leastEq scalarEq c
          (x.relabel k) (u.relabel k) (t.relabel h) (w.relabel k)
          (ctx.relabel g) (result.relabel g) (dom.relabel g) (cod.relabel g) (fn.relabel g) (arg.relabel g)
          (sc.relabel a) (st.relabel a) (before.relabel a) (after.relabel a) r (goal.relabel k)
          xHeld uHeld parsedNow scope srcNow dstNow known
        intro ζ b Ω d e f arg₀ bind body under row
        let o := b ∘ k
        have keepO : ∀ f ∈ Γ, f.relabel o ∈ Ω := keepsCompose throughΓ under
        have movedApp := renameInto appNow b Ω under
        rw [acceptsRename] at movedApp
        have movedDirect := renameInto stepNow b Ω under
        rw [directRename] at movedDirect
        have movedX := renameInto xHeld b Ω under
        have movedU := renameInto uHeld b Ω under
        simp only [unaryRename,sucRelabel,zRelabel] at movedX movedU
        have movedParsed := renameInto parsedNow b Ω under
        rw [inputsRename] at movedParsed
        have final := use ζ o Ω ((t.relabel h).relabel b)
          ((ctx.relabel g).relabel b) ((result.relabel g).relabel b)
          ((dom.relabel g).relabel b) ((cod.relabel g).relabel b) ((fn.relabel g).relabel b)
          ((arg.relabel g).relabel b) ((sc.relabel a).relabel b) ((st.relabel a).relabel b)
          ((after.relabel a).relabel b) (q.relabel b) (r.relabel b) d e f arg₀ bind body keepO
          (by simpa only [o,Term.relabel_relabel,Function.comp_assoc] using movedApp)
          (by simpa only [o,Term.relabel_relabel,Function.comp_assoc] using movedDirect)
          (by simpa only [o,Term.relabel_relabel,Function.comp_assoc] using movedX)
          (by simpa only [o,Term.relabel_relabel,Function.comp_assoc] using movedU)
          (by simpa only [o,Term.relabel_relabel,Function.comp_assoc] using movedParsed)
          (by simpa only [q,o,Term.relabel_relabel,Function.comp_assoc] using row)
        simpa only [o,formulaRelabelComposition] using final
      simpa only [k,p,m,formulaRelabelComposition] using done
    exact next
  exact reported

#print axioms exact_BetaTargetPhysicalCertificate
#print axioms exact_BetaTargetOutcomeOnLiteralWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1
