module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionFieldsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellFailureProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionSyntaxProof (belowInstantiate)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn emb bindEmbedding varBind liftBind sucSubst)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases withHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparseFieldInductionTargets (someCons)
open NumberedWindowInternalSparseFieldExistentialProof (someConsCases)
open NumberedWindowInternalSparseFieldCellFailureProof (openFailure)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headerRejectOfNot)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (matrixTermCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1 (matrixHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
  (fusionBoundPolicyRename fusionBelowRawRename fusionColumnRename matrixFusionInputsSubst
    exact_MatrixFusionAtRawIntro exact_MatrixFusionRawInduction)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionFieldsProofV1
  (exact_MatrixFusionFields exact_MatrixFusionRejectedTerm exact_MatrixFusionRejectedArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsProofV1 (exact_MatrixFusionCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weaker {Δ : List (Formula α)} {P : Formula α}
    (held : D B Γ P) (keep : ∀ f ∈ Γ, f ∈ Δ) : D B Δ P :=
  held.map (Derivation.weakening keep)

private theorem columnInstantiate (term : Bool) (F G J : Program 3)
    (env arg pushed depth intermediate result raw : OTerm α) :
    instantiate (fusionColumn term F G J (.var (.inr 0))
      (env.relabel Sum.inl) (arg.relabel Sum.inl) (pushed.relabel Sum.inl)
      (depth.relabel Sum.inl) (intermediate.relabel Sum.inl) (result.relabel Sum.inl)) (emb raw) =
      fusionColumn term F G J raw env arg pushed depth intermediate result := by
  rw [instantiate,bindEmbedding]
  cases term <;> simp only [fusionColumn,matrixColumnReport,Bool.false_eq_true,if_false,if_true,
    impSubst,conjunctionSubst,programSubst,matrixFusionInputsSubst,sucSubst,varBind,liftBind]

private theorem retape (term : Bool) (F G J : Program 3)
    (raw shape env arg pushed depth intermediate result : OTerm α)
    (same : D B Γ (eqn raw shape)) :
    (D B Γ (fusionBelowRaw F G J raw) → D B Γ (fusionBelowRaw F G J shape)) ∧
    (D B Γ (fusionColumn term F G J shape env arg pushed depth intermediate result) →
      D B Γ (fusionColumn term F G J raw env arg pushed depth intermediate result)) := by
  obtain ⟨equal⟩ := same
  constructor
  · rintro ⟨earlier⟩
    let predicate := below (lift (fusionPredicate F G J (α := α))) (.var (.inr 0))
    have shifted := Derivation.equalityElimination predicate (emb raw) (emb shape) equal
    dsimp only [predicate] at shifted
    rw [belowInstantiate,belowInstantiate] at shifted
    exact ⟨shifted earlier⟩
  · rintro ⟨point⟩
    let predicate : Formula (α ⊕ Fin 1) :=
      fusionColumn term F G J (.var (.inr 0)) (env.relabel Sum.inl)
        (arg.relabel Sum.inl) (pushed.relabel Sum.inl) (depth.relabel Sum.inl)
        (intermediate.relabel Sum.inl) (result.relabel Sum.inl)
    have shifted := Derivation.equalityElimination predicate (emb shape) (emb raw) (symm equal)
    dsimp only [predicate] at shifted
    rw [columnInstantiate,columnInstantiate] at shifted
    exact ⟨shifted point⟩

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

set_option maxHeartbeats 500000 in
private theorem termAtRaw (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α)
    (earlier : D B Γ (fusionBelowRaw F G J raw))
    (policy : D B Γ (fusionBoundPolicy F G J env arg pushed)) :
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result) := by
  let goal := fusionColumn true F G J raw env arg pushed depth intermediate result
  apply routeCases matrixHeaders raw goal
  · intro tag arity listed Δ keep active
    have previous := weaker earlier keep
    have localPolicy := weaker policy keep
    apply exact_OpenCoverHeaderFields tag arity B α Δ raw goal active
    intro β j Θ fields stay len _ same
    let q := raw.relabel j
    let shape := rawCons (numeral tag) (packedBody fields)
    let e := env.relabel j
    let a := arg.relabel j
    let p := pushed.relabel j
    let d := depth.relabel j
    let h := intermediate.relabel j
    let l := result.relabel j
    have prior := renameInto previous j Θ stay
    rw [fusionBelowRawRename] at prior
    have found := renameInto localPolicy j Θ stay
    rw [fusionBoundPolicyRename] at found
    have moved := retape true F G J q shape e a p d h l same
    have output := moved.2
      (exact_MatrixFusionFields F G J B β Θ tag arity fields e a p d h l listed len (moved.1 prior) found)
    simpa only [goal,fusionColumnRename] using output
  · intro Δ _ rejected
    apply exact_MatrixFusionRejectedTerm F G J raw env arg pushed depth intermediate result
    intro bound tag arity atTag listed
    have inLayout : (tag,arity) ∈ (matrixTermCases bound).map (fun x => (x.1,x.2.1)) :=
      List.mem_map.mpr ⟨(tag,arity,atTag),listed,rfl⟩
    exact rejected tag arity inLayout

private theorem argsAtRaw (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α)
    (earlier : D B Γ (fusionBelowRaw F G J raw))
    (policy : D B Γ (fusionBoundPolicy F G J env arg pushed)) :
    D B Γ (fusionColumn false F G J raw env arg pushed depth intermediate result) := by
  let goal := fusionColumn false F G J raw env arg pushed depth intermediate result
  let C := someCons raw
  apply formulaCases C goal
  · apply someConsCases raw goal ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Θ head tail keep cell
    let q := raw.relabel j
    let shape := rawCons head tail
    let e := env.relabel j
    let a := arg.relabel j
    let p := pushed.relabel j
    let d := depth.relabel j
    let h := intermediate.relabel j
    let l := result.relabel j
    have prior := renameInto (withHyp earlier C) j Θ keep
    rw [fusionBelowRawRename] at prior
    have found := renameInto (withHyp policy C) j Θ keep
    rw [fusionBoundPolicyRename] at found
    have moved := retape false F G J q shape e a p d h l (consEquation q head tail cell)
    have output := moved.2
      (exact_MatrixFusionCons F G J B β Θ head tail e a p d h l (moved.1 prior) found)
    simpa only [goal,fusionColumnRename] using output
  · obtain ⟨failure⟩ := openFailure B α raw
    have noCell : D B (C.not :: Γ) C.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have reject := closedApply ⟨Derivation.conjunctionRight failure⟩ noCell
    exact exact_MatrixFusionRejectedArgs F G J raw env arg pushed depth intermediate result reject

theorem exact_MatrixFusionRawColumns : MatrixFusionRawColumns := by
  intro term F G J B α Γ raw env arg pushed depth intermediate result earlier policy
  cases term with
  | false => exact argsAtRaw F G J raw env arg pushed depth intermediate result earlier policy
  | true => exact termAtRaw F G J raw env arg pushed depth intermediate result earlier policy

theorem exact_OpenMatrixFusion : MatrixFusion := by
  apply exact_MatrixFusionRawInduction
  intro F G J B α Γ raw earlier
  apply exact_MatrixFusionAtRawIntro F G J raw
  intro β j Δ v keep
  let A := fusionBoundPolicy F G J (v 0) (v 1) (v 2)
  let Θ := A :: Δ
  have policy : D B Θ A := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have prior := renameInto earlier j Θ (fun f mem => List.mem_cons_of_mem _ (keep f mem))
  rw [fusionBelowRawRename] at prior
  have term := exact_MatrixFusionRawColumns true F G J B β Θ (raw.relabel j)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) prior policy
  have args := exact_MatrixFusionRawColumns false F G J B β Θ (raw.relabel j)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) prior policy
  exact (andIntro term args).map Derivation.implicationIntroduction

#print axioms exact_MatrixFusionRawColumns
#print axioms exact_OpenMatrixFusion

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawProofV1
