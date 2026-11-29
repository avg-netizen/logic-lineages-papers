module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMembersProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalAddressFieldsThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof

/-! The original selected application continuation at that joined window.
Target SHA-256 `bfa6e03669a8e7a7aeadfbb5c125ffd0bc7a06121266ae281684facf58618d62`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralFiniteScalarGuardProof
  (finiteCodes finiteScalar storedTypeIn)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename hasOnRename)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseCanonicalAddressFieldsThinProof (reported)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (graph3Rename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralApplicationProofV1 (exact_CanonicalAuxiliaryApplicationOnJoined)
open Paper16AccessibilityMilestoneRawDepthChildAuxWindowProofV1 (exact_JoinedAuxiliaryChildWindows)
open Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1
open Paper16AccessibilityMilestoneRawDepthChildCasesTargetsV1 (ApplicationContinuation)
open Paper16AccessibilityMilestoneRawDepthChildTypingProofV1 (exact_CanonicalApplicationOperandTypes)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (typedRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn typedOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)

attribute [local irreducible] programGraph

private theorem depthRename {α β : Type} (n q : OTerm α) (j : α → β) :
    (rawDepthAt n q).relabel j = rawDepthAt (n.relabel j) (q.relabel j) := by
  simp only [rawDepthAt, programRename, binaryInputsRename, sucRelabel, zRelabel]

private theorem contextOfCarrier {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}
    (A : InstalledWindow S K W) (Q : Program 3) (c : Nat) {α : Type} {Γ : List (Formula α)}
    (eq : A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W))
    (q ctx ty raw : OTerm α) (held : D A.presentation c Γ (carrierOn A c q))
    (addr : D A.presentation c Γ (addressReport q ctx ty raw)) :
    D A.presentation c Γ (unary A.contextGuard (suc z) ctx) := by
  let B := sourceBody A.presentation c
  let i := addressScalar A.contextGuard A.typeGuard Q A.least
  have scalar : D A.presentation c Γ (unary A.scalar (suc z) q) :=
    (exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
      false c B α Γ q).mp held
  rw [eq] at scalar
  obtain ⟨accepted⟩ := ID1Completion.InternalAcceptanceConjunctionProof.conjunctionRecover
    i (storedTypeIn (finiteCodes W)) ![q] scalar
  obtain ⟨law⟩ := reported A.contextGuard A.typeGuard Q A.least B α Γ q ctx ty raw
  obtain ⟨addr⟩ := addr
  have checks := Derivation.implicationElimination
    (Derivation.conjunctionLeft (Derivation.implicationElimination law addr))
    (Derivation.conjunctionLeft accepted)
  exact ⟨Derivation.conjunctionLeft checks⟩

theorem exact_RawDepthApplicationCasesOnJoined : RawDepthApplicationCasesOnJoined := by
  intro S K W A s X base T V baseM cv tv Tg C Q Base scalar least transport selected guards
    codes finite c τ typing α Γ n q ctx ty raw dom cod fn arg goal depth carrier typed address win self packed use
  let B := sourceBody A.presentation c
  let E := recursiveTypedMemo Base
  let arrow := rawCons dom cod
  let parent := auxiliaryTerm dom cod fn arg
  have context := contextOfCarrier A Q c scalar q ctx ty raw carrier address
  have literal := NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof.windowRawTransport
    Q ctx ty raw parent packed win
  obtain ⟨_, _, _, fnCover, argCover⟩ :=
    exact_JoinedAuxiliaryChildWindows s base Tg V tv baseM B α Γ ctx ty dom cod fn arg literal
  have fFound := exact_OpenLeastOnFromCoverage C E s ctx arrow fn fnCover
  have aFound := exact_OpenLeastOnFromCoverage C E s ctx dom arg argCover
  apply casesLeastOn C E s ctx arrow fn goal fFound
  intro β j Δ f keep fMin
  have next := renameInto aFound j Δ keep
  rw [hasOnRename] at next
  apply casesLeastOn C E s (ctx.relabel j) (dom.relabel j) (arg.relabel j) (goal.relabel j) next
  intro γ k Ω a stay aMin
  let m := k ∘ j
  have retain (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel m ∈ Ω := by
    simpa only [m, formulaRelabelComposition] using stay _ (keep φ mem)
  have move (φ : Formula α) (h : D A.presentation c Γ φ) :
      D A.presentation c Ω (φ.relabel m) := renameInto h m Ω retain
  have dp := move _ depth
  simp only [depthRename,sucRelabel] at dp
  have ad := move _ address
  rw [addressReportRename] at ad
  have gc := move _ context
  simp only [unaryRename,sucRelabel,zRelabel] at gc
  have w := move _ win
  rw [windowRename] at w
  have sl := move _ self
  simp only [graph3Rename,sucRelabel] at sl
  have pk := move _ packed
  rw [eqnRelabel,auxiliaryRename] at pk
  have tyP := move _ typed
  rw [typedRename] at tyP
  have fMin' := renameInto fMin k Ω stay
  simp only [leastOnRename, arrow, rawConsRename, Term.relabel_relabel] at fMin'
  simp only [Term.relabel_relabel] at aMin
  let x := addressTerm (ctx.relabel m) (rawCons (dom.relabel m) (cod.relabel m)) (f.relabel k)
  let u := addressTerm (ctx.relabel m) (dom.relabel m) a
  obtain ⟨typeEq, _, _, fDepth, fCarrier, aDepth, aCarrier, applies⟩ :=
    exact_CanonicalAuxiliaryApplicationOnJoined S K W A s X base T V baseM scalar least rfl
      transport selected guards codes finite c γ Ω (n.relabel m) (q.relabel m) (ctx.relabel m)
      (ty.relabel m) (raw.relabel m) (dom.relabel m) (cod.relabel m) (fn.relabel m)
      (arg.relabel m) (f.relabel k) a dp ad gc w sl pk fMin' aMin
  rw [formulaRelabelComposition]
  apply exact_CanonicalApplicationOperandTypes S K W A c τ typing γ Ω (q.relabel m)
    (ctx.relabel m) (ty.relabel m) (raw.relabel m) (dom.relabel m) (cod.relabel m)
    (f.relabel k) a (goal.relabel m) tyP ad typeEq fCarrier aCarrier
  intro σ listed typedArg
  let P := typedOn A (.arrow σ τ) x
  have typedFn : D A.presentation c (P :: Ω) P :=
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact use σ listed γ m (P :: Ω) x u (fun φ mem => List.mem_cons_of_mem _ (retain φ mem))
    (addOne P fDepth) (addOne P fCarrier) typedFn
    (addOne P aDepth) (addOne P aCarrier) typedArg (addOne P applies)

#print axioms exact_RawDepthApplicationCasesOnJoined

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralCasesProofV1
