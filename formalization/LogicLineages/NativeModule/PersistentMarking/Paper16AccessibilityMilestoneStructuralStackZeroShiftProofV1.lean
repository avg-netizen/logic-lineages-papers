module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftGuardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The unchanged original syntax introduces the actual unit zero-shift guard.
Frozen target SHA-256 `f7a2489d265292e4aff26bc0d015c14efd0572de81bb4bfdc2c5be958332ad24`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionSyntaxProof (belowInstantiate)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z suc eqn zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftScopeProofV1
  (zeroEarlierRename exact_ZeroAtEarlier exact_ZeroScopeIntro exact_ZeroStrongInduction exact_ZeroAtCutoff)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftPackedProofV1 (exact_ZeroShiftPackedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEmptyArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftGuardProofV1 (exact_OpenZeroShiftGuard)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftGuard zeroShiftRaw)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (q : Formula α) :=
  Nonempty (Derivation B Γ q)

private theorem earlierRetape (T A : Program 1) (x y : OTerm α)
    (same : D B Γ (eqn x y)) (held : D B Γ (zeroEarlier T A x)) :
    D B Γ (zeroEarlier T A y) := by
  let motive : Formula (α ⊕ Fin 1) := below (lift (zeroPredicate T A)) (.var (.inr 0))
  have syntaxAt (q : OTerm α) : instantiate motive (emb q) = zeroEarlier T A q :=
    belowInstantiate (zeroPredicate T A) q
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := held
  have atX : Derivation B Γ (instantiate motive (emb x)) := by rw [syntaxAt]; exact d
  have atY := Derivation.equalityElimination motive (emb x) (emb y) e atX
  exact ⟨by simpa only [syntaxAt] using atY⟩

private theorem guardRetape (T : Program 1) (x y : OTerm α)
    (same : D B Γ (eqn x y)) (held : D B Γ (valid T x)) :
    D B Γ (valid T y) := by
  apply inputsTransport T (suc z) ![x] ![y] _ held
  intro i
  obtain rfl := Fin.eq_zero i
  exact same

private theorem shiftRetapeInput (F : Program 3) (out cutoff x y : OTerm α)
    (same : D B Γ (eqn x y)) (held : G B Γ F out ![z,cutoff,x]) :
    G B Γ F out ![z,cutoff,y] :=
  inputsTransport F out ![z,cutoff,x] ![z,cutoff,y] (fun i =>
    Fin.cases ⟨refl z⟩ (Fin.cases ⟨refl cutoff⟩ (Fin.cases same (fun j => Fin.elim0 j))) i) held

private theorem termRetape (cutoff x y : OTerm α) (same : D B Γ (eqn x y))
    (held : D B Γ (zeroTerm cutoff x)) : D B Γ (zeroTerm cutoff y) :=
  outputTransport matrixShiftValue (suc x) (suc y) ![z,cutoff,y] (same.map congSuc)
    (shiftRetapeInput matrixShiftValue (suc x) cutoff x y same held)

private theorem argsRetape (cutoff x y : OTerm α) (same : D B Γ (eqn x y))
    (held : D B Γ (zeroArgs cutoff x)) : D B Γ (zeroArgs cutoff y) := by
  let F := matrixArgumentValue matrixShiftBound
  exact outputTransport F x y ![z,cutoff,y] same (shiftRetapeInput F x cutoff x y same held)

private theorem termStep (Ann Ty Head Arrow : Program 1) (raw cutoff : OTerm α) :
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    D B Γ (zeroEarlier T A raw) → D B Γ (valid T raw) → D B Γ (zeroTerm cutoff raw) := by
  intro T A earlier accepted
  have heads := exact_GuardHeaders Ann Ty Head Arrow B α Γ raw accepted
  let goal := zeroTerm cutoff raw
  apply exact_OpenCoverOriginalHeaderCases T layout B α Γ raw goal
    (by simpa only [valid,unary] using accepted) heads
  intro tag arity inLayout β j Δ fields keep length reports equal _ run
  let shape := rawCons (numeral tag) (packedBody fields)
  let old := raw.relabel j
  let k := cutoff.relabel j
  have prior := renameInto earlier j Δ keep
  simp only [zeroEarlierRename] at prior
  have expected := exact_ZeroShiftPackedTerm Ann Ty Head Arrow B β Δ tag arity fields k
    inLayout length (earlierRetape T A old shape equal prior)
    (guardRetape T old shape equal (by simpa only [valid,unary] using run))
  simp only [goal,zeroTerm,programRename,tripleInputsRename,sucRelabel,zRelabel]
  exact termRetape k shape old (equal.map symm) expected

private theorem argsStep (Ann Ty Head Arrow : Program 1) (raw cutoff : OTerm α) :
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    D B Γ (zeroEarlier T A raw) → D B Γ (valid A raw) → D B Γ (zeroArgs cutoff raw) := by
  intro T A earlier accepted
  let goal := zeroArgs cutoff raw
  apply exact_GuardArgumentCases Ann Ty Head Arrow B α Γ raw goal accepted
  · let Δ := eqn raw z :: Γ
    have nil := exact_MatrixEmptyArgumentValue matrixShiftBound B α Δ z cutoff
    exact argsRetape cutoff z raw ⟨symm (Derivation.hypothesis List.mem_cons_self)⟩ nil
  · intro β j Δ head tail keep same props
    let old := raw.relabel j
    let shape := rawCons head tail
    let k := cutoff.relabel j
    have prior := renameInto earlier j Δ keep
    simp only [zeroEarlierRename] at prior
    have children := earlierRetape T A old shape same prior
    obtain ⟨h,t⟩ := exact_OpenRawConsBounds B β Δ head tail
    obtain ⟨typing⟩ := props
    obtain ⟨left⟩ := exact_ZeroAtEarlier T A shape head k h children
    obtain ⟨right⟩ := exact_ZeroAtEarlier T A shape tail k t children
    have headRun := Derivation.implicationElimination (.conjunctionLeft left) (.conjunctionLeft typing)
    have tailRun := Derivation.implicationElimination (.conjunctionRight right) (.conjunctionRight typing)
    have result := exact_MatrixProjectedCons matrixShiftBound B β Δ z k head tail head tail
      (by simpa only [zeroTerm,matrixShiftValue] using (Nonempty.intro headRun))
      (by simpa only [zeroArgs] using (Nonempty.intro tailRun))
    simp only [goal,zeroArgs,programRename,tripleInputsRename,zRelabel]
    exact argsRetape k shape old (same.map symm) result

theorem exact_ZeroShiftGuardStep : ZeroShiftGuardStep := by
  intro Ann Ty Head Arrow B α Γ raw T A earlier
  apply exact_ZeroScopeIntro T A raw
  intro β j Δ cutoff keep
  have prior := renameInto earlier j Δ keep
  simp only [zeroEarlierRename] at prior
  let q := raw.relabel j
  have term : D B Δ ((valid T q).imp (zeroTerm cutoff q)) := by
    apply Nonempty.map Derivation.implicationIntroduction
    exact termStep Ann Ty Head Arrow q cutoff (withHyp prior _)
      ⟨Derivation.hypothesis List.mem_cons_self⟩
  have args : D B Δ ((valid A q).imp (zeroArgs cutoff q)) := by
    apply Nonempty.map Derivation.implicationIntroduction
    exact argsStep Ann Ty Head Arrow q cutoff (withHyp prior _)
      ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨first⟩ := term
  obtain ⟨second⟩ := args
  exact ⟨Derivation.conjunctionIntroduction first second⟩

theorem exact_StructuralZeroShift : StructuralZeroShift := by
  intro Ann Ty Head Arrow B α Γ raw cutoff T A
  have rows := exact_ZeroStrongInduction (B := B) (Γ := Γ) exact_ZeroShiftGuardStep Ann Ty Head Arrow raw
  obtain ⟨atK⟩ := exact_ZeroAtCutoff T A raw cutoff rows
  obtain ⟨atZ⟩ := exact_ZeroAtCutoff T A raw z rows
  refine ⟨fun h => h.map (Derivation.implicationElimination (.conjunctionLeft atK)),
    fun h => h.map (Derivation.implicationElimination (.conjunctionRight atK)),?_⟩
  rintro ⟨accepted⟩
  have matrix := Derivation.implicationElimination (.conjunctionLeft atZ) accepted
  have paired := Derivation.conjunctionIntroduction accepted matrix
  change D B Γ (unary (zeroShiftGuard T) (suc z) raw)
  exact (exact_OpenZeroShiftGuard T B α Γ raw).mpr ⟨paired⟩

#print axioms exact_ZeroShiftGuardStep
#print axioms exact_StructuralZeroShift

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftProofV1
