module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellFailureProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionSyntaxProof (belowInstantiate)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn emb eqnRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases withHyp)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalSparseFieldInductionTargets (someCons)
open NumberedWindowInternalSparseFieldExistentialProof (someConsCases)
open NumberedWindowInternalSparseFieldCellFailureProof (openFailure)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headerRejectOfNot)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (matrixTermCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1 (matrixHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
  (exact_MatrixPassRetape matrixInterchangeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
  (exact_InterchangeAtIntro exact_MatrixInterchangeRawInduction interchangeBelowRename interchangeBoundRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsProofV1
  (exact_OpenMatrixInterchangeFields exact_OpenMatrixInterchangeRejectedTerm exact_OpenMatrixInterchangeRejectedArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryProofV1 (exact_OpenMatrixInterchangeBinary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weaker {Δ : List (Formula α)} {P : Formula α}
    (held : D B Γ P) (keep : ∀ f ∈ Γ, f ∈ Δ) : D B Δ P :=
  held.map (Derivation.weakening keep)

private theorem weakerReports {Δ : List (Formula α)} (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (held : MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d li lo ri ro)
    (keep : ∀ f ∈ Γ, f ∈ Δ) :
    MatrixInterchangeReports term F G J L B Δ raw a b c e af bf cf ef d li lo ri ro :=
  ⟨weaker held.leftInner keep,weaker held.leftOuter keep,weaker held.rightInner keep,weaker held.rightOuter keep⟩

private theorem moveBelow (F G J L : Program 3) (raw shape : OTerm α)
    (same : D B Γ (eqn raw shape)) (held : D B Γ (interchangeBelow F G J L raw)) :
    D B Γ (interchangeBelow F G J L shape) := by
  obtain ⟨equal⟩ := same
  obtain ⟨earlier⟩ := held
  let pred := below (lift (interchangePredicate F G J L (α := α))) (.var (.inr 0))
  have shifted := Derivation.equalityElimination pred (emb raw) (emb shape) equal
  dsimp only [pred] at shifted
  rw [belowInstantiate,belowInstantiate] at shifted
  exact ⟨shifted earlier⟩

private theorem moveReports (term : Bool) (F G J L : Program 3)
    (raw shape a b c e af bf cf ef d li lo ri ro : OTerm α)
    (same : D B Γ (eqn raw shape))
    (held : MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d li lo ri ro) :
    MatrixInterchangeReports term F G J L B Γ shape a b c e af bf cf ef d li lo ri ro :=
  ⟨exact_MatrixPassRetape term F B α Γ a af d raw shape li same held.leftInner,held.leftOuter,
    exact_MatrixPassRetape term J B α Γ c cf d raw shape ri same held.rightInner,held.rightOuter⟩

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

set_option maxHeartbeats 780000 in
private theorem termShapeCases (F G J L : Program 3)
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (prior : D B Γ (interchangeBelow F G J L raw))
    (policy : D B Γ (interchangeBound F G J L a b c e af bf cf ef))
    (actual : MatrixInterchangeReports true F G J L B Γ raw a b c e af bf cf ef d li lo ri ro) :
    D B Γ (eqn lo ro) := by
  let goal := eqn lo ro
  apply routeCases matrixHeaders raw goal
  · intro tag arity listed Δ keep active
    have old := weaker prior keep
    have bound := weaker policy keep
    have observed := weakerReports true F G J L raw a b c e af bf cf ef d li lo ri ro actual keep
    apply exact_OpenCoverHeaderFields tag arity B α Δ raw goal active
    intro β j Θ fields stay count _ equal
    let r := raw.relabel j
    let shape := rawCons (numeral tag) (packedBody fields)
    let a' := a.relabel j
    let b' := b.relabel j
    let c' := c.relabel j
    let e' := e.relabel j
    let af' := af.relabel j
    let bf' := bf.relabel j
    let cf' := cf.relabel j
    let ef' := ef.relabel j
    let d' := d.relabel j
    let li' := li.relabel j
    let lo' := lo.relabel j
    let ri' := ri.relabel j
    let ro' := ro.relabel j
    have before := renameInto old j Θ stay
    have policies := renameInto bound j Θ stay
    have passes := matrixInterchangeReportsRename true F G J L raw a b c e af bf cf ef d li lo ri ro j stay observed
    simp only [interchangeBelowRename] at before
    simp only [interchangeBoundRename] at policies
    have result := exact_OpenMatrixInterchangeFields F G J L B β Θ tag arity fields
      a' b' c' e' af' bf' cf' ef' d' li' lo' ri' ro' listed count
      (moveBelow F G J L r shape equal before) policies
      (moveReports true F G J L r shape a' b' c' e' af' bf' cf' ef' d' li' lo' ri' ro' equal passes)
    simpa only [goal,eqnRelabel] using result
  · intro Δ keep rejected
    apply exact_OpenMatrixInterchangeRejectedTerm F G J L B α Δ raw a b c e af bf cf ef d li lo ri ro
    · intro P tag arity atTag listed
      have inLayout : (tag,arity) ∈ (matrixTermCases P).map (fun x => (x.1,x.2.1)) :=
        List.mem_map.mpr ⟨(tag,arity,atTag),listed,rfl⟩
      exact rejected tag arity inLayout
    · exact weakerReports true F G J L raw a b c e af bf cf ef d li lo ri ro actual keep

set_option maxHeartbeats 670000 in
private theorem argsShapeCases (F G J L : Program 3)
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (prior : D B Γ (interchangeBelow F G J L raw))
    (policy : D B Γ (interchangeBound F G J L a b c e af bf cf ef))
    (actual : MatrixInterchangeReports false F G J L B Γ raw a b c e af bf cf ef d li lo ri ro) :
    D B Γ (eqn lo ro) := by
  let goal := eqn lo ro
  let C := someCons raw
  apply formulaCases C goal
  · apply someConsCases raw goal ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ head tail keep cell
    let r := raw.relabel j
    let shape := rawCons head tail
    let a' := a.relabel j
    let b' := b.relabel j
    let c' := c.relabel j
    let e' := e.relabel j
    let af' := af.relabel j
    let bf' := bf.relabel j
    let cf' := cf.relabel j
    let ef' := ef.relabel j
    let d' := d.relabel j
    let li' := li.relabel j
    let lo' := lo.relabel j
    let ri' := ri.relabel j
    let ro' := ro.relabel j
    have equal := consEquation r head tail cell
    have before := renameInto (withHyp prior C) j Δ keep
    have policies := renameInto (withHyp policy C) j Δ keep
    have old := weakerReports false F G J L raw a b c e af bf cf ef d li lo ri ro actual
      (fun f mem => List.mem_cons_of_mem C mem)
    have passes := matrixInterchangeReportsRename false F G J L raw a b c e af bf cf ef d li lo ri ro j keep old
    simp only [interchangeBelowRename] at before
    simp only [interchangeBoundRename] at policies
    have result := exact_OpenMatrixInterchangeBinary .arguments F G J L B β Δ z z z head tail
      a' b' c' e' af' bf' cf' ef' d' li' lo' ri' ro' (moveBelow F G J L r shape equal before) policies
      (moveReports false F G J L r shape a' b' c' e' af' bf' cf' ef' d' li' lo' ri' ro' equal passes)
    simpa only [goal,eqnRelabel] using result
  · obtain ⟨failure⟩ := openFailure B α raw
    have noCell : D B (C.not :: Γ) C.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have reject := closedApply ⟨Derivation.conjunctionRight failure⟩ noCell
    exact exact_OpenMatrixInterchangeRejectedArgs F G J L B α (C.not :: Γ)
      raw a b c e af bf cf ef d li lo ri ro reject
      (weakerReports false F G J L raw a b c e af bf cf ef d li lo ri ro actual
        (fun f mem => List.mem_cons_of_mem C.not mem))

private theorem withEarlier (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α)
    (prior : D B Γ (interchangeBelow F G J L raw))
    (policy : D B Γ (interchangeBound F G J L a b c e af bf cf ef)) :
    D B Γ (interchangeColumn term F G J L raw a b c e af bf cf ef d li lo ri ro) := by
  let C := (matrixPass term F a af d raw li ⊓ matrixPass term G b bf d li lo) ⊓
    (matrixPass term J c cf d raw ri ⊓ matrixPass term L e ef d ri ro)
  have data : D B (C :: Γ) C := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have actual : MatrixInterchangeReports term F G J L B (C :: Γ)
      raw a b c e af bf cf ef d li lo ri ro :=
    ⟨andLeft (andLeft data),andRight (andLeft data),andLeft (andRight data),andRight (andRight data)⟩
  have conclusion : D B (C :: Γ) (eqn lo ro) := by
    cases term
    · exact argsShapeCases F G J L raw a b c e af bf cf ef d li lo ri ro
        (withHyp prior C) (withHyp policy C) actual
    · exact termShapeCases F G J L raw a b c e af bf cf ef d li lo ri ro
        (withHyp prior C) (withHyp policy C) actual
  exact conclusion.map Derivation.implicationIntroduction

theorem exact_MatrixInterchange : MatrixInterchange := by
  apply exact_MatrixInterchangeRawInduction
  intro F G J L B α Γ raw prior
  apply exact_InterchangeAtIntro F G J L raw
  intro β j Δ v keep
  let C := interchangeBound F G J L (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  let Θ := C :: Δ
  have policy : D B Θ C := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have prior' := renameInto prior j Θ (fun f mem => List.mem_cons_of_mem C (keep f mem))
  simp only [interchangeBelowRename] at prior'
  have term := withEarlier true F G J L (raw.relabel j)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) prior' policy
  have args := withEarlier false F G J L (raw.relabel j)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) prior' policy
  exact (andIntro term args).map Derivation.implicationIntroduction

#print axioms exact_MatrixInterchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeProofV1
