module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceFinishTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScopedLambdaDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `01be7306e28b76e0b16af7e066784ee7958df2800f4cd6ff88f1a4a18f61cafe`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceFinishProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress rebuildAddress)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (betaTargetRename)
open Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedProofV1 (exact_OpenActualRawPositiveReported)
open Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceFinishTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeScopedLambdaDispatchProofV1 (reflected)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp)

attribute [local irreducible] programGraph

theorem exact_OpenGeneralInstanceFinish : OpenGeneralInstanceFinish := by
  intro S K W A bt c Va Q M C B replay α Γ x u w' src ctx ty arg a inner b left right before after parsed goal w
    actualContext parser targetAddr gc gt scalar tape firstLeast lastLeast beta use
  apply replay α Γ arg src ctx ty a inner b left right parsed goal actualContext parser tape
  intro β j Δ fresh keep result
  let cx := ctx.relabel j
  let t := ty.relabel j
  let l := left.relabel j
  let r := right.relabel j
  let low := before.relabel j
  let high := after.relabel j
  let source := addressTerm cx t low
  let target := w'.relabel j
  have targetReport : D B Δ (addressReport target cx t high) := by
    simpa only [addressReportRename,target,cx,t,high] using renameInto targetAddr j Δ keep
  have contextOK : D B Δ (unary A.contextGuard (suc z) cx) := by
    simpa only [unaryRename,sucRelabel,zRelabel,cx] using renameInto gc j Δ keep
  have typeOK : D B Δ (unary A.typeGuard (suc z) t) := by
    simpa only [unaryRename,sucRelabel,zRelabel,t] using renameInto gt j Δ keep
  have targetOK : D B Δ (unary A.scalar (suc z) target) := by
    simpa only [unaryRename,sucRelabel,zRelabel,target] using renameInto scalar j Δ keep
  have lhs : G B Δ A.least (suc low) ![cx,t,l] := by
    simpa only [programRename,tripleInputsRename,sucRelabel,low,cx,t,l] using renameInto firstLeast j Δ keep
  have rhs : G B Δ A.least (suc high) ![cx,t,r] := by
    simpa only [programRename,tripleInputsRename,sucRelabel,high,cx,t,r] using renameInto lastLeast j Δ keep
  let eqCase := eqn l r
  let rawCase := programGraph A.raw (suc z) ![cx,t,l,fresh,r]
  let targetCase := eqn target source ⊔ edge A.presentation false c source target
  change D B Δ (eqCase ⊔ rawCase) at result
  have equal : D B (eqCase :: Δ) targetCase := by
    let wk : ∀ f ∈ Δ, f ∈ eqCase :: Δ := fun f mem => List.mem_cons_of_mem _ mem
    have moved := exact_OpenStrictRetapeTypeAndRaw A.least cx t t l r (suc low) (reflected t) hyp
      (lhs.map (Derivation.weakening wk))
    have codes := (valueUnique A.least (suc high) (suc low) ![cx,t,r]
      (rhs.map (Derivation.weakening wk)) moved).map cancelSuc
    obtain ⟨same⟩ := rebuildAddress target cx t high cx t low (targetReport.map (Derivation.weakening wk))
      (reflected cx) (reflected t) codes
    exact ⟨orLeft same⟩
  have positive : D B (rawCase :: Δ) targetCase := by
    let wk : ∀ f ∈ Δ, f ∈ rawCase :: Δ := fun f mem => List.mem_cons_of_mem _ mem
    obtain ⟨run⟩ := exact_OpenActualRawPositiveReported S K W A c β (rawCase :: Δ) source target
      cx t l fresh r low high (exact_OriginalLiteralAddressReport cx t low)
      (targetReport.map (Derivation.weakening wk)) (contextOK.map (Derivation.weakening wk))
      (typeOK.map (Derivation.weakening wk)) hyp (lhs.map (Derivation.weakening wk))
      (rhs.map (Derivation.weakening wk)) (targetOK.map (Derivation.weakening wk))
    exact ⟨orRight run⟩
  obtain ⟨cases⟩ := result
  obtain ⟨once⟩ := equal
  obtain ⟨again⟩ := positive
  have law : D B Δ targetCase :=
    ⟨disjunctionElimination cases (Derivation.implicationIntroduction once) (Derivation.implicationIntroduction again)⟩
  have found := renameInto beta j Δ keep
  rw [betaTargetRename] at found
  exact use β j Δ keep found (by simpa only [w,renameAddress,targetCase,source,target,cx,t,low] using law)

#print axioms exact_OpenGeneralInstanceFinish

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceFinishProofV1
