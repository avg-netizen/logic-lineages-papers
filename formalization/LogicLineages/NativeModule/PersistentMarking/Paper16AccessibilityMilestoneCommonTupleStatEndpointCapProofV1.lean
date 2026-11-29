module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof

/-! Frozen1bcf1527108bb8ad8a308a2a2f7e6bb261cf43f8a61136c6a4cb603bd553e7a1.
Actual positive filtered least reports expose the real selected covers. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast rawContext)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictFullPrimitiveReport)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover)
open Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsProofV1 (exact_OpenSelectedCoverSeedBound)
open Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenProofV1 (exact_OpenStatOwnerCapReport)
open Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1 (exact_JoinedMemoKeepsCover)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1 (exact_OpenStatUnaryReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1 (statDirectFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel statTypeCap)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatEndpointCapTargetsV1
attribute [local irreducible] programGraph

private theorem atCovers {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (C : Program 3) (E : Program 4) (s : Settings) (stable : KeepsCover C s E)
    (ctx ty q r a b yc xc : OTerm α)
    (ql : D B Γ (leastOnGraph C E s ctx ty q a)) (rl : D B Γ (leastOnGraph C E s ctx ty r b))
    (yp : D B Γ (unary (scratchVertices C s) yc b)) (xp : D B Γ (unary (scratchVertices C s) xc a)) :
    D B Γ (ltF q (add yc xc) ⊓ (ltF r (add yc xc) ⊓
      programGraph (statOwnerCap C s) (add yc xc) ![addressTerm ctx ty b,addressTerm ctx ty a])) := by
  have qb := exact_OpenSelectedCoverSeedBound C E s stable B α Γ ctx ty q a xc ql xp
  have rb := exact_OpenSelectedCoverSeedBound C E s stable B α Γ ctx ty r b yc rl yp
  obtain ⟨qcap⟩ := strictWeakTrans q xc (add yc xc) qb (rightWeakAdd yc xc)
  obtain ⟨rcap⟩ := strictWeakTrans r yc (add yc xc) rb (leftWeakAdd yc xc)
  obtain ⟨addressB⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty b
  obtain ⟨addressA⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty a
  have bRaw : D B Γ (unary rawLeast b (addressTerm ctx ty b)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight addressB))⟩
  have aRaw : D B Γ (unary rawLeast a (addressTerm ctx ty a)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight addressA))⟩
  obtain ⟨cap⟩ := exact_OpenStatOwnerCapReport C s B α Γ (addressTerm ctx ty b) (addressTerm ctx ty a)
    b a yc xc bRaw aRaw yp xp
  exact ⟨Derivation.conjunctionIntroduction qcap (Derivation.conjunctionIntroduction rcap cap)⟩

theorem exact_OpenFilteredStatEndpointCap : OpenFilteredStatEndpointCap := by
  intro C Base s stable B α Γ ctx ty q r a b goal qSelected rSelected next
  let E := recursiveTypedMemo Base
  have qLeast : D B Γ (leastOnGraph C E s ctx ty q a) :=
    exact_OpenStrictFullPrimitiveReport (packedLeastOn C E s) ctx ty q a qSelected
  have rLeast : D B Γ (leastOnGraph C E s ctx ty r b) :=
    exact_OpenStrictFullPrimitiveReport (packedLeastOn C E s) ctx ty r b rSelected
  apply exact_OpenStatUnaryReports 2 (scratchVertices C s) B α Γ ![b,a] goal
  intro β j Δ covers keep reports
  have y := reports 0
  have x := reports 1
  change D B Δ (unary (scratchVertices C s) (covers 0) (b.relabel j)) at y
  change D B Δ (unary (scratchVertices C s) (covers 1) (a.relabel j)) at x
  have ql := renameInto qLeast j Δ keep
  have rl := renameInto rLeast j Δ keep
  rw [leastOnRename] at ql rl
  obtain ⟨data⟩ := atCovers C E s stable (ctx.relabel j) (ty.relabel j) (q.relabel j) (r.relabel j)
    (a.relabel j) (b.relabel j) (covers 0) (covers 1) ql rl y x
  exact next β j Δ (add (covers 0) (covers 1)) keep
    ⟨Derivation.conjunctionLeft data⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight data)⟩

theorem exact_OpenActualStatEndpointCap : OpenActualStatEndpointCap := by
  intro s X base T V TV baseM C Base
  exact exact_OpenFilteredStatEndpointCap C Base s (exact_JoinedMemoKeepsCover s X base T V TV baseM)

theorem exact_OpenStatPairFuelReport : OpenStatPairFuelReport := by
  intro C s K B α Γ ctx ty a b cap fuel capReport direct
  let xs : Fin 2 → OTerm α := ![addressTerm ctx ty b,addressTerm ctx ty a]
  obtain ⟨address⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty a
  have context : D B Γ (unary rawContext ctx (addressTerm ctx ty a)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight address)⟩
  have ctxReport : D B Γ (programGraph (atEndpoint rawContext 1) ctx xs) :=
    unaryValue rawContext (.projection 1) ctx (addressTerm ctx ty a) xs context (projectionValue 1 xs)
  apply compositionValue statDirectFuel
    (![statOwnerCap C s,atEndpoint rawContext 1,literal 2 (statTypeCap K)] : Fin 3 → Program 2)
    fuel xs ![cap,ctx,numeral (statTypeCap K)] direct
  intro i
  exact Fin.cases capReport (Fin.cases ctxReport
    (Fin.cases (literalGraph (statTypeCap K) xs) (fun noIndex => Fin.elim0 noIndex))) i
#print axioms exact_OpenFilteredStatEndpointCap
#print axioms exact_OpenActualStatEndpointCap
#print axioms exact_OpenStatPairFuelReport
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapProofV1
