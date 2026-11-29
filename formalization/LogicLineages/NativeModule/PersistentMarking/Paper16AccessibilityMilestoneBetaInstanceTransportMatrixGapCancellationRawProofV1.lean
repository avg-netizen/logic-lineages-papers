module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationFieldsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headerRejectOfNot)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (matrixTermCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
  (exact_CancellationRawInduction exact_CancellationAtRawIntro cancellationBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRetapeProofV1
  (exact_MatrixGapCancellationRetape cancellationTermRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1 (exact_MatrixGapCancellationRejectedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationFieldsProofV1 (exact_MatrixGapCancellationFields)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawArgsProofV1 (exact_MatrixGapCancellationArbitraryArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weaker {Δ : List (Formula α)} {F : Formula α}
    (held : D B Γ F) (keep : ∀ f ∈ Γ, f ∈ Δ) : D B Δ F :=
  held.map (Derivation.weakening keep)

private theorem routeCases (flags : List (Nat × Nat)) (raw : OTerm α) (goal : Formula α)
    (hit : ∀ tag arity, (tag,arity) ∈ flags → ∀ Δ : List (Formula α),
      (∀ f ∈ Γ, f ∈ Δ) → D B Δ (unary (header tag arity) (suc z) raw) → D B Δ goal)
    (miss : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      (∀ tag arity, (tag,arity) ∈ flags → D B Δ (unary (header tag arity) z raw)) →
      D B Δ goal) :
    D B Γ goal := by
  induction flags generalizing Γ with
  | nil => exact miss Γ (fun _ mem => mem) (by intro _ _ mem; cases mem)
  | cons pair rest ih =>
    obtain ⟨tag,arity⟩ := pair
    let check := unary (header tag arity) (suc z) raw
    apply formulaCases check goal
    · exact hit tag arity List.mem_cons_self (check :: Γ) (fun _ mem => List.mem_cons_of_mem _ mem)
        ⟨Derivation.hypothesis List.mem_cons_self⟩
    · apply ih (Γ := check.not :: Γ)
      · intro t a listed Δ keep accepted
        exact hit t a (List.mem_cons_of_mem _ listed) Δ
          (fun f mem => keep f (List.mem_cons_of_mem _ mem)) accepted
      · intro Δ keep rejects
        apply miss Δ (fun f mem => keep f (List.mem_cons_of_mem _ mem))
        intro t a listed
        rcases List.mem_cons.mp listed with same | later
        · cases same
          exact headerRejectOfNot tag arity raw ⟨Derivation.hypothesis (keep check.not List.mem_cons_self)⟩
        · exact rejects t a later

theorem exact_MatrixGapCancellationArbitraryTerm : MatrixGapCancellationArbitraryTerm := by
  intro H B α Γ raw arg amount cutoff position raised expected earlier
  let goal := cancellationTerm H raw arg amount cutoff position raised expected
  apply routeCases matrixHeaders raw goal
  · intro tag arity listed Δ keep active
    have previous := weaker earlier keep
    apply exact_OpenCoverHeaderFields tag arity B α Δ raw goal active
    intro β j Θ fields stay len _ same
    let q := raw.relabel j
    let shape := rawCons (numeral tag) (packedBody fields)
    let a := arg.relabel j
    let n := amount.relabel j
    let c := cutoff.relabel j
    let posHere := position.relabel j
    let h := raised.relabel j
    let l := expected.relabel j
    have prior := renameInto previous j Θ stay
    rw [cancellationBelowRawRename] at prior
    have moved := exact_MatrixGapCancellationRetape H B β Θ q shape a n c posHere h l same
    have result := moved.2.1
      (exact_MatrixGapCancellationFields H B β Θ tag arity fields a n c posHere h l listed len (moved.1 prior))
    simpa only [goal,cancellationTermRename] using result
  · intro Δ keep rejected
    apply exact_MatrixGapCancellationRejectedTerm H B α Δ raw arg amount cutoff position raised expected
    intro bound tag arity atTag listed
    have inLayout : (tag,arity) ∈ (matrixTermCases bound).map (fun x => (x.1,x.2.1)) :=
      List.mem_map.mpr ⟨(tag,arity,atTag),listed,rfl⟩
    exact rejected tag arity inLayout

/-- Exact open cancellation for the actual numbered matrix, at every
raw code, cutoffs and outputs. The original arithmetic derivation
performs strong induction with the bound parameters scoped inside it. -/
theorem exact_OpenMatrixShiftCancellation : MatrixGapCancellation := by
  apply exact_CancellationRawInduction
  intro H B α Γ raw earlier
  apply exact_CancellationAtRawIntro H raw
  · intro β j Δ arg amount cutoff position raised expected keep
    have prior := renameInto earlier j Δ keep
    rw [cancellationBelowRawRename] at prior
    exact exact_MatrixGapCancellationArbitraryTerm H B β Δ (raw.relabel j)
      arg amount cutoff position raised expected prior
  · intro β j Δ arg amount cutoff position raised expected keep
    have prior := renameInto earlier j Δ keep
    rw [cancellationBelowRawRename] at prior
    exact exact_MatrixGapCancellationArbitraryArgs H B β Δ (raw.relabel j)
      arg amount cutoff position raised expected prior

#print axioms exact_MatrixGapCancellationArbitraryTerm
#print axioms exact_OpenMatrixShiftCancellation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawProofV1
