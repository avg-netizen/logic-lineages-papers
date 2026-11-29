module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBetaExistsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `047cd12af2d5bd693f8a5b206d52113a81525471981ff1e6f9c4a022dba269f5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof (exact_OpenLambdaRead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1 (exact_KnownBetaArgumentObservation)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1 (exact_BetaObservationSwap)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCommonTupleBetaExistsProofV1 (exact_OpenActualTypedBetaExists)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1 (exact_OpenPositiveLambdaBetaGuard)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph

theorem exact_StrictPhysicalBetaObservation : StrictPhysicalBetaObservation := by
  intro U L B α Γ ctx dom cod arg f body image selected shape run
  have fields := exact_OpenLambdaRead (B := B) (Γ := Γ) dom body
  have head : D B Γ (programGraph (header 2 2) (suc z) ![f]) :=
    headTransport (header 2 2) (suc z) (lambdaTerm dom body) f Fin.elim0 (shape.map symm) fields.1
  have read : D B Γ (unary (field 1) body f) :=
    headTransport (field 1) body (lambdaTerm dom body) f Fin.elim0 (shape.map symm) fields.2.2
  have obs := (exact_BetaObservationSwap U L B α Γ f ctx dom cod arg (suc selected)).trans
    (exact_KnownBetaArgumentObservation U L B α Γ f ctx dom cod arg body image (suc selected) read run)
  have guard := exact_OpenPositiveLambdaBetaGuard U L B α Γ ctx dom cod arg f selected
  exact ⟨fun held => obs.mp (guard.mp held).2, fun least => guard.mpr ⟨head,obs.mpr least⟩⟩

set_option maxHeartbeats 420000 in
theorem exact_OpenStrictTypedBetaColumns : OpenStrictTypedBetaColumns := by
  intro S K F Decl DA R TV HV fallback s P V Va Q U M decl headers B α Γ ctx dom cod arg a b goal
    argQ aQ bQ use
  have headersVa := exact_UnitAuxSyntaxHeaders V TV headers
  apply exact_OpenActualTypedBetaExists S K F Decl DA R TV HV fallback decl headers B α Γ ctx dom cod
    arg a goal argQ aQ
  intro β j Δ left keep leftU leftQ
  have arg₁ : D B Δ (windowAt Q (ctx.relabel j) (dom.relabel j) (arg.relabel j)) := by
    simpa only [windowRename] using renameInto argQ j Δ keep
  have body₁ : D B Δ (windowAt Q (rawCons (dom.relabel j) (ctx.relabel j)) (cod.relabel j) (b.relabel j)) := by
    simpa only [windowRename,rawConsRename] using renameInto bQ j Δ keep
  apply exact_OpenActualTypedBetaExists S K F Decl DA R TV HV fallback decl headers B β Δ
    (ctx.relabel j) (dom.relabel j) (cod.relabel j) (arg.relabel j) (b.relabel j)
    (goal.relabel j) arg₁ body₁
  intro γ k Ω right retain rightU rightQ
  let m := k ∘ j
  have keepBoth : ∀ f ∈ Γ, f.relabel m ∈ Ω := by
    intro f hf
    simpa only [m,formulaRelabelComposition] using retain (f.relabel j) (keep f hf)
  have leftU' : G B Ω U (suc (left.relabel k)) ![arg.relabel m,a.relabel m] := by
    simpa only [G,m,programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] using
      renameInto leftU k Ω retain
  have rightU' : G B Ω U (suc right) ![arg.relabel m,b.relabel m] := by
    simpa only [m,Term.relabel_relabel] using rightU
  have leftQ' : D B Ω (windowAt Q (ctx.relabel m) (cod.relabel m) (left.relabel k)) := by
    simpa only [m,windowRename,Term.relabel_relabel] using renameInto leftQ k Ω retain
  have rightQ' : D B Ω (windowAt Q (ctx.relabel m) (cod.relabel m) right) := by
    simpa only [m,Term.relabel_relabel] using rightQ
  have leftMatrix : D B Ω (matrixColumnReport true M (arg.relabel m) z (a.relabel m) (left.relabel k)) :=
    exact_OpenInstalledMatrixPositive Va (matrixShiftHit Va) headersVa B γ Ω
      (arg.relabel m) (a.relabel m) (left.relabel k) leftU'
  have rightMatrix : D B Ω (matrixColumnReport true M (arg.relabel m) z (b.relabel m) right) :=
    exact_OpenInstalledMatrixPositive Va (matrixShiftHit Va) headersVa B γ Ω
      (arg.relabel m) (b.relabel m) right rightU'
  have out := use γ m Ω (left.relabel k) right keepBoth leftQ' rightQ' leftU' rightU' leftMatrix rightMatrix
  simpa only [m,formulaRelabelComposition] using out

#print axioms exact_StrictPhysicalBetaObservation
#print axioms exact_OpenStrictTypedBetaColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsProofV1
