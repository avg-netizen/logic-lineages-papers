module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverFittedMemoStepSelectionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSettingsGrammarGuardOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalStrictAuxWindowHeaderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof

/-! Coherent-base successor of the previously checked finite-front proof.
The original object-term conclusion uses the actual coherent window. Target
hashes and the source mapping are recorded in
`verification/codex-after-fable-2026-11-28/RAW-CALIBRATION-SOURCE-MAP.md`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue zeroSuccessorCases headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter currentKey)
open NumberedWindowInternalAuxMeasureStepTargets (shapeCheck)
open NumberedWindowInternalAuxWindowOpenTargets (contextStep windowGraph)
open NumberedWindowInternalCoverFittedMemoStepSelectionProof (exact_OpenSelectedFittedStepCases)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictMemberRetape)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
  (windowRawTransport windowRename zeroWindow)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (refitGuard)
open NumberedWindowInternalSettingsGrammarGuardOpenProof (exact_OpenSettingsRefitGuardReports)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalStrictAuxWindowHeaderProof (exact_OpenStrictAuxWindowAtHeader)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxPositive strictAuxUpdate strictAuxWindow)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1 (exact_OpenFiniteResultBase)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne)

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1 (exact_OpenCoherentBase)

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem baseAtStep (base : Program 2) (G : Program 1)
    (ctx prior ty old : OTerm α)
    (notAux : D B Γ (unary termShape z (suc prior)))
    (step : D B Γ (contextStep (strictAuxUpdate base G) (suc ty) prior old ctx)) :
    D B Γ (programGraph base (suc ty) ![ctx,suc prior]) := by
  let raw := suc prior
  let tape : Fin 4 → OTerm α := ![prior,old,ctx,z]
  have key : D B Γ (programGraph currentKey raw tape) :=
    unaryGraph .succ (.projection 0) raw prior tape (successorValue ![prior]) (projectionValue 0 tape)
  have rejected := unaryGraph termShape currentKey z raw tape notAux key
  have picked := zeroBranchElim shapeCheck (binaryAfter base (.projection 2) currentKey)
    (strictAuxPositive G) (suc ty) tape rejected step
  apply compositionRecover base ![.projection 2,currentKey] (suc ty) tape ![ctx,raw] picked
  intro i
  exact Fin.cases (projectionValue 2 tape) (Fin.cases key (fun k => Fin.elim0 k)) i

private theorem memFromGuard (s : Settings) (T TV : Program 1) (ty : OTerm α)
    (hit : D B Γ (unary (selectedBiAuxType s T TV) (suc z) ty)) :
    D B Γ (literalMembership s.types ty) := by
  obtain ⟨parts⟩ := conjunctionRecover (refitGuard s T) TV ![ty] hit
  obtain ⟨law⟩ := exact_OpenSettingsRefitGuardReports s T B α Γ ty
  exact ⟨Derivation.conjunctionRight
    (Derivation.implicationElimination (Derivation.conjunctionLeft law)
      (Derivation.conjunctionLeft parts))⟩

private theorem fromNonAux (s : Settings) (base lexical : Program 2) (G : Program 1)
    (ctx ty raw : OTerm α)
    (held : D B Γ (windowGraph (strictAuxWindow (coherentBase (finiteResultBase s base) lexical) G) ctx ty raw))
    (noAux : D B Γ (unary termShape z raw)) :
    D B Γ (literalMembership s.types ty) := by
  let base' := coherentBase (finiteResultBase s base) lexical
  let W := strictAuxWindow base' G
  apply zeroSuccessorCases Γ raw (literalMembership s.types ty)
  · have same : D B (eqn raw z :: Γ) (eqn raw z) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have atZero := windowRawTransport W ctx ty raw z same (addOne (eqn raw z) held)
    exact (zeroWindow (strictAuxUpdate base' G) ctx ty atZero).map Derivation.explosion
  · intro β j Δ prior keep same
    rw [membershipRename]
    have held' := renameInto held j Δ keep
    rw [windowRename] at held'
    have noAux' := renameInto noAux j Δ keep
    simp only [unaryRename,zRelabel] at noAux'
    have read := headTransport termShape z (raw.relabel j) (suc prior) Fin.elim0 same noAux'
    let c := ctx.relabel j
    let t := ty.relabel j
    have atSucc := windowRawTransport W c t (raw.relabel j) (suc prior) same held'
    apply exact_OpenSelectedFittedStepCases base' G prior c t (literalMembership s.types t) atSucc
    intro γ k Ξ old keepStep step
    rw [membershipRename]
    have shape := renameInto read k Ξ keepStep
    change D B Ξ ((unary termShape z (suc prior)).relabel k) at shape
    simp only [unaryRename,sucRelabel,zRelabel] at shape
    have baseRun := baseAtStep base' G (c.relabel k) (prior.relabel k) (t.relabel k) old shape step
    have former := ((exact_OpenCoherentBase (finiteResultBase s base) lexical B γ Ξ
      (c.relabel k) (suc (prior.relabel k)) (t.relabel k)).mp baseRun).1
    exact ((exact_OpenFiniteResultBase s base B γ Ξ (c.relabel k) (suc (prior.relabel k))
      (t.relabel k)).mp former).2

theorem exact_CoherentJoinedWindowFiniteType : CoherentJoinedWindowFiniteType := by
  intro s base lexical T V TV baseM B α Γ ctx ty raw W held
  let base' := coherentBase (finiteResultBase s base) lexical
  let G := selectedBiAuxType s T TV
  let C := measuredStrictCover V TV baseM
  let Wₛ := strictAuxWindow base' G
  obtain ⟨sealed,_⟩ :=
    (exact_OpenJoinedAuxiliaryWindow s base' G V TV baseM ctx ty raw).mp held
  have strict : D B Γ (windowGraph Wₛ ctx ty raw) := (exact_OpenSealedWindow C s Wₛ ctx ty raw).1 sealed |>.1
  let H := unary termShape (suc z) raw
  let goal := literalMembership s.types ty
  apply byCases H goal
  · have head : D B (H :: Γ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
    apply exact_OpenStrictAuxWindowAtHeader base' G B α (H :: Γ) ctx ty raw goal (addOne H strict) head
    intro β j Δ _ cod _ _ _ _ _ same children
    change D B Δ ((literalMembership s.types ty).relabel j)
    rw [membershipRename]
    obtain ⟨children⟩ := children
    obtain ⟨same⟩ := same
    have attached := memFromGuard s T TV cod
      ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft children)⟩
    exact exact_OpenStrictMemberRetape s.types cod (ty.relabel j) ⟨symm same⟩ attached
  · have no : D B (H.not :: Γ) H.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have rejected : D B (H.not :: Γ) (unary termShape z raw) := by
      change D B (H.not :: Γ) ((unary termShape (suc z) raw).not) at no
      unfold termShape nodeGood at no ⊢
      exact conjunctionReject _ _ ![raw] no
    exact fromNonAux s base lexical G ctx ty raw (addOne H.not strict) rejected

#print axioms exact_CoherentJoinedWindowFiniteType

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowProofV1
