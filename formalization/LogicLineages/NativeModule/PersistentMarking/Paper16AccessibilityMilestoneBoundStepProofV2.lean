module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundStepTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicNeutralStepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityDownwardSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Proof of the frozen `BoundStepOnHeadWindow`
(`Paper16AccessibilityMilestoneBoundStepTargetsV2`; Fable D2, 28 November 2026). Template:
`NumberedWindowInternalLiteralAtomicNeutralStepProof.exact_OpenLiteralAtomicVariableStep` with the
free-variable raw guard replaced by `exact_OpenBoundRawStep`:

1. the recognizer gives `x = (ctx, t, (1; t, n))`;
2. the least report of the raw source `q` is that node, and `headerLeast` returns the head cell
   of `q`, so `q` has head cell 1;
3. the raw step from `q` ends in a bottom-shaped `r = (3; f)` (`exact_OpenBoundRawStep`), admitted
   by the joined window at the address type;
4. the window leaf at a bottom key reports the stored type (`StoredTypeLeaf 3 1`): the address
   type is `f`;
5. `guardedLeast` keeps a bottom as its own least representative, so `y = (ctx', f, (3; f))`,
   which the bottom recognizer accepts. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundStepProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.Source
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof
  (programRename equalEqn headTransport outputTransport valueUnique)
open ID1Completion.InternalComputabilityDownwardSyntaxProof (edgeRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelope (nodeGood field)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (packedBody rawConsRename unaryRename inputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalAtomicRefinement (atomSource bottomSource)
open NumberedWindowInternalAtomicRefinementObjectTargets (packedBottomTerm)
open NumberedWindowInternalAtomicRefinementObjectChecks (exact_OpenAtomicRecognition)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalNeutralFactsTargets (atom direct)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralAddressedChildReportsProof (S hop)
open NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof (exact_OpenPhysicalUnderlyingReports)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalLiteralAtomicAddressDecodeProof (nodeAsGuard)
open NumberedWindowInternalLiteralAtomicShapeDecodeProof (exact_OpenLiteralAtomicShapeDecode)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralAtomicLeastShapeProof
  (bottomAtom queryAtInput exact_OpenLiteralAtomicGuardedLeastSingleton)
open NumberedWindowInternalLiteralAtomicAddressReportProof
  (renameAddress alignSource rebuildAddress)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastKeeps)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowHop)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (headerReject)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2
  (inputsTransport joinedWindowHalves baseValueAtNonAuxWindow)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)
open Paper16AccessibilityMilestoneHeadRawStepProofV2 (exact_OpenBoundRawStep)
open Paper16AccessibilityMilestoneBoundStepTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem conjRename {β : Type} (P Q : Formula α) (j : α → β) :
    (P ⊓ Q).relabel j = P.relabel j ⊓ Q.relabel j := rfl

/-- An address report moves along a renaming. -/
theorem moveReport {β : Type} (y a b d : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (h : D B Γ (addressReport y a b d)) :
    D B Δ (addressReport (y.relabel j) (a.relabel j) (b.relabel j) (d.relabel j)) := by
  have m := renameInto h j Δ keep
  simp only [addressReport,conjRename,unaryRename,sucRelabel,zRelabel] at m
  exact m

/-- The head cell of a least representative chosen by `headerLeast` is the head cell of the
queried raw term. -/
theorem headOfLeastSource (L : Program 3) (ctx ty q t : OTerm α) (k : Nat)
    (h : D B Γ (programGraph (headerLeast L) (suc t) ![ctx,ty,q]))
    (known : D B Γ (unary cellHead (numeral k) t)) :
    D B Γ (unary cellHead (numeral k) q) := by
  apply programCases cellHead ![q] _
  intro β j Δ a keep head
  rw [unaryRename,numeralRename]
  rw [inputsRename] at head
  have h' := renameInto h j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at h'
  have known' := renameInto known j Δ keep
  rw [unaryRename,numeralRename] at known'
  have atT := exact_OpenLiteralHeaderLeastKeeps L (ctx.relabel j) (ty.relabel j) (q.relabel j)
    (t.relabel j) a h' head
  have eq := valueUnique cellHead a (numeral k) ![t.relabel j] atT known'
  exact outputTransport cellHead a (numeral k) ![q.relabel j] eq head

/-- The shape test and the field-0 report of a literal bottom node. -/
theorem bottomReports (f : OTerm α) :
    D B Γ (unary (nodeGood (literal 1 3) 1) (suc z) (bottomTerm f)) ∧
      D B Γ (unary (field 0) f (bottomTerm f)) := by
  have tag : D B Γ (unary (literal 1 3) (numeral 3) (rawCons (numeral 3) (packedBody [f]))) := by
    unfold unary
    exact literalGraph 3 _
  have p := packedNode (body := B) (Γ := Γ) (literal 1 3) (numeral 3) [f] tag
  exact ⟨p.1,p.2.1⟩

/-- A joined window report at a key that is a literal bottom node: the requested type is the
stored type. -/
theorem bottomKeyType (s : Settings) (base : Program 2) (Tg V TV baseM : Program 1)
    (stored : StoredTypeLeaf 3 1 base) (ctx ty r f : OTerm α)
    (window : D B Γ (windowAt (joinedAuxiliaryWindow s base Tg V TV baseM) ctx ty r))
    (shape : D B Γ (eqn r (bottomTerm f))) : D B Γ (eqn ty f) := by
  let Q := joinedAuxiliaryWindow s base Tg V TV baseM
  have moved : D B Γ (windowAt Q ctx ty (bottomTerm f)) := by
    apply inputsTransport Q (suc z) ![ctx,ty,r] ![ctx,ty,bottomTerm f] _ window
    intro i
    exact Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases shape
      (fun noIndex => Fin.elim0 noIndex))) i
  obtain ⟨strict,_,_⟩ := joinedWindowHalves s base Tg V TV baseM ctx ty (bottomTerm f) moved
  obtain ⟨shaped,fieldAt⟩ := bottomReports (B := B) (Γ := Γ) f
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 3 : OTerm α) (packedBody [f])
  have head : D B Γ (unary cellHead (numeral 3) (bottomTerm f)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have notAux : D B Γ (unary termShape z (bottomTerm f)) :=
    headerReject 3 6 4 (by decide) (bottomTerm f) head
  have computed : D B Γ (programGraph base (suc ty) ![ctx,bottomTerm f]) :=
    baseValueAtNonAuxWindow base Tg ctx _ ty notAux strict
  exact stored B α Γ ctx (bottomTerm f) ty f shaped fieldAt computed

/-- The address-level step law at a literal bound-variable address, for arbitrary scalar and
guard programs: the template `exact_OpenLiteralAtomicFreeDirectBottom` at tag 1. -/
theorem boundDirectBottom (s : Settings) (base : Program 2) (Tg V TV baseM Vb : Program 1)
    (U : Program 2) (leaves : Nat → Program 3) (other L₁ : Program 3)
    (stored : StoredTypeLeaf 3 1 base)
    (i cv tv : Program 1) (raw : Program 5) (L : Program 3) (c : Nat) (x y ctx t n : OTerm α)
    (rawEq : raw = selectedJoinedRaw s base Tg V TV baseM
      (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other)))
    (leastEq : L = guardedLeast (headerLeast L₁)) :
    let R := rawWithTarget i cv tv raw L
    let data := S i cv tv R L
    let B := sourceBody data c
    D B Γ (eqn x (addressTerm ctx t (rawCons (numeral 1) (packedBody [t,n])))) →
    D B Γ (direct data (hop cv tv R L) c x y) →
    D B Γ (atom bottomSource y) := by
  subst rawEq
  subst leastEq
  intro R data B shape edge
  apply exact_OpenPhysicalUnderlyingReports i cv tv _ _ c x y (atom bottomSource y) edge
  intro β j Δ sc st before after cert q w r keep source target _ _ _ calls
  rw [atomRename]
  have part := renameInto shape j Δ keep
  simp only [eqnRelabel,renameAddress,packedBody,rawConsRename,numeralRename,zRelabel] at part
  let ty := t.relabel j
  let name := n.relabel j
  let node : OTerm β := rawCons (numeral 1) (packedBody [ty,name])
  have part' : D B Δ (eqn (x.relabel j) (addressTerm (ctx.relabel j) ty node)) := part
  have aligned := alignSource (x.relabel j) (ctx.relabel j) ty node sc st before part' source
  obtain ⟨row⟩ := calls
  let reports := Derivation.conjunctionRight row
  let queries := Derivation.conjunctionRight reports
  have rawAcc : D B Δ (programGraph (selectedJoinedRaw s base Tg V TV baseM
      (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other)))
      (suc z) ![sc,st,q,w,r]) := ⟨Derivation.conjunctionLeft reports⟩
  have leastQ : D B Δ (programGraph (guardedLeast (headerLeast L₁)) (suc before) ![sc,st,q]) :=
    ⟨Derivation.conjunctionLeft queries⟩
  have leastR : D B Δ (programGraph (guardedLeast (headerLeast L₁)) (suc after) ![sc,st,r]) :=
    ⟨Derivation.conjunctionRight queries⟩
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) (numeral 1 : OTerm β) (packedBody [ty,name])
  have litHead : D B Δ (unary cellHead (numeral 1) node) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  obtain ⟨same⟩ := aligned.2.2
  have beforeHead : D B Δ (unary cellHead (numeral 1) before) :=
    headTransport cellHead (numeral 1) node before ![] ⟨symm same⟩ litHead
  obtain ⟨hl⟩ := exact_OpenAtomicLeastReport (headerLeast L₁) sc st q before leastQ
  have headerQ : D B Δ (programGraph (headerLeast L₁) (suc before) ![sc,st,q]) :=
    ⟨Derivation.conjunctionLeft hl⟩
  have qHead := headOfLeastSource L₁ sc st q before 1 headerQ beforeHead
  obtain ⟨shaped,_,rWindow⟩ := exact_OpenBoundRawStep s base Tg V TV baseM Vb U leaves other
    B β Δ sc st q w r qHead rawAcc
  apply exact_OpenLiteralRootPayload 3 1 z r z _ (nodeAsGuard 3 1 r shaped)
  intro γ l Ω fields stay len eqr _
  rcases fields with _ | ⟨f,_ | ⟨g,rest⟩⟩ <;> simp at len
  rw [atomRename]
  have eqr' : D B Ω (eqn (r.relabel l) (bottomTerm f)) := eqr
  have win := renameInto rWindow l Ω stay
  rw [windowRename] at win
  have typeEq : D B Ω (eqn (st.relabel l) f) :=
    bottomKeyType s base Tg V TV baseM stored (sc.relabel l) (st.relabel l) (r.relabel l) f
      win eqr'
  have lr := renameInto leastR l Ω stay
  simp only [programRename,tripleInputsRename,sucRelabel] at lr
  obtain ⟨sameR⟩ := eqr'
  have checked : D B Ω (unary atomicTest (suc z) (r.relabel l)) :=
    headTransport atomicTest (suc z) (bottomTerm f) (r.relabel l) ![] ⟨symm sameR⟩ (bottomAtom f)
  obtain ⟨leastSame⟩ := exact_OpenLiteralAtomicGuardedLeastSingleton (headerLeast L₁)
    (sc.relabel l) (st.relabel l) (r.relabel l) (after.relabel l) lr
    (queryAtInput (r.relabel l) (after.relabel l) checked)
  have final : D B Ω (eqn (after.relabel l) (bottomTerm f)) := ⟨trans (symm leastSame) sameR⟩
  have tgt := moveReport (y.relabel j) sc st after l Ω stay target
  have result := rebuildAddress ((y.relabel j).relabel l) (sc.relabel l) (st.relabel l)
    (after.relabel l) (sc.relabel l) f (bottomTerm f) tgt ⟨refl (sc.relabel l)⟩ typeEq final
  have asShape : D B Ω (equal ((y.relabel j).relabel l) (packedBottomTerm (sc.relabel l) f)) := by
    rw [equalEqn]
    exact result
  obtain ⟨star⟩ := exact_OpenAtomicRecognition.2 B γ Ω ((y.relabel j).relabel l) (sc.relabel l) f
    asShape
  exact ⟨Derivation.conjunctionRight star⟩

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

theorem exact_BoundStepOnHeadWindow : BoundStepOnHeadWindow := by
  intro S K W A s base Tg V baseM Vb U leaves other L₁ rawEq leastEq stored c α Γ x y _ bound edge
  let B := sourceBody A.presentation c
  have known : D B Γ (programGraph (atomSource 1 (1 + 1)) (suc z) ![x]) := bound
  apply exact_OpenLiteralAtomicShapeDecode 1 1 x (atom bottomSource y) known
  intro β j Δ ctx t tail keep size literal
  rcases tail with _ | ⟨n,_ | ⟨a,rest⟩⟩ <;> simp at size
  rw [atomRename]
  have actual := renameInto edge j Δ keep
  simp only [direct,edgeRename] at actual
  exact boundDirectBottom s base Tg V A.typeGuard baseM Vb U leaves other L₁ stored
    A.scalar A.contextGuard A.typeGuard A.raw A.least c (x.relabel j) (y.relabel j) ctx t n
    rawEq leastEq literal actual

#print axioms exact_BoundStepOnHeadWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundStepProofV2
