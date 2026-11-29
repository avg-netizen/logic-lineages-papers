module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRootFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof

/-! Frozen target 3d5db1bb44370f0d19881ab87df3f2b8a8bad5004848c29888e6f192d4cd50fc. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRootFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (quintInputsRename)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelProofV1
  (exact_OpenContextHeaderMin exact_OpenContextEmptyLeafFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextRootFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2 (boundedContextOutput boundedContextResult)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
  (boundedContextOutputRename boundedContextOutputIntro)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1 (exact_SelectPreparedWitnessCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1 (exact_OpenStrictDualRootPayloadCases)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem ContextRootFuelInput.move {Q : Program 3} {old raw : Program 5}
    {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)} {ctx ty q w r n cap bound : OTerm α}
    (data : ContextRootFuelInput Q old raw B Γ ctx ty q w r n cap bound)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) :
    ContextRootFuelInput Q old raw B Δ (ctx.relabel j) (ty.relabel j) (q.relabel j)
      (w.relabel j) (r.relabel j) (n.relabel j) (cap.relabel j) (bound.relabel j) := by
  constructor
  · simpa only [windowRename] using renameInto data.source j Δ keep
  · simpa only [windowRename] using renameInto data.target j Δ keep
  · simpa only [programRename,quintInputsRename,sucRelabel,zRelabel] using
      renameInto data.oldPositive j Δ keep
  · simpa only [programRename,quintInputsRename,sucRelabel,zRelabel] using
      renameInto data.actualPositive j Δ keep
  · simpa only [orderRename,sucRelabel] using renameInto data.sourceBound j Δ keep
  · simpa only [orderRename,sucRelabel] using renameInto data.targetBound j Δ keep
  · simpa only [orderRename,sucRelabel] using renameInto data.withinCap j Δ keep
  · simpa only [programRename,binaryInputsRename] using renameInto data.funds j Δ keep

private theorem classified (tag arity : Nat) (shape : (tag,arity) ∈ shapes) :
    (tag = 0 ∧ arity = 1) ∨ (tag = 2 ∧ arity = 3) ∨ (tag = 4 ∧ arity = 1) ∨
      (arity = 0 ∧ tag ≤ 7) := by
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with h | h | h | h | h | h | h | h <;> omega

private theorem singletonFields {α : Type} (fields : List (OTerm α)) (length : fields.length = 1) :
    ∃ one, fields = [one] := by
  cases fields with
  | nil => simp at length
  | cons h t =>
    have empty : t = [] := by simpa using length
    exact ⟨h,by rw [empty]⟩

private theorem tripleFields {α : Type} (fields : List (OTerm α)) (length : fields.length = 3) :
    ∃ a b c, fields = [a,b,c] := by
  cases fields with
  | nil => simp at length
  | cons a tail =>
    cases tail with
    | nil => simp at length
    | cons b tail =>
      cases tail with
      | nil => simp at length
      | cons c tail =>
        have empty : tail = [] := by simpa using length
        exact ⟨a,b,c,by rw [empty]⟩

private theorem witnessEq {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (w payload literal : OTerm α) (root : D B Γ (eqn w (rootWitnessTerm payload)))
    (fields : D B Γ (eqn payload literal)) : D B Γ (eqn w (rootWitnessTerm literal)) := by
  obtain ⟨actual⟩ := root
  obtain ⟨same⟩ := exact_SelectPreparedWitnessCongruence B α Γ payload literal fields
  exact ⟨trans actual same⟩

theorem exact_OpenContextRootFuel : OpenContextRootFuel := by
  intro C s leaf other rawBase base rawT V T Q raw B old cases α Γ ctx ty q w r n cap bound input isRoot
  let goal := boundedContextOutput raw ctx ty q r bound
  apply exact_OpenStrictDualRootPayloadCases C s leaf other rawBase base rawT V T B α Γ
    ctx ty q w r goal input.oldPositive isRoot
  intro β j Δ tag arity payload fields keep shape length packed _ literal guard held
  let c := ctx.relabel j
  let t := ty.relabel j
  let a := q.relabel j
  let b := r.relabel j
  let cert := w.relabel j
  let m := n.relabel j
  let limit := cap.relabel j
  let fuel := bound.relabel j
  let data := ContextRootFuelInput.move input j Δ keep
  simp only [goal,boundedContextOutputRename]
  have finish (small : D B Δ (ID1Completion.InternalOriginalOrderSyntaxProof.ltF cert (suc fuel))) :
      D B Δ (boundedContextOutput raw c t a b fuel) :=
    boundedContextOutputIntro raw c t a b fuel cert (andI data.actualPositive small)
  rcases classified tag arity shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,tagBound⟩
  · obtain ⟨stamp,rfl⟩ := singletonFields fields length
    exact finish (cases.mark β Δ c t a cert b m limit fuel stamp data (witnessEq cert payload _ packed literal))
  · obtain ⟨flag,index,domains,rfl⟩ := tripleFields fields length
    exact finish (cases.select β Δ c t a cert b m limit fuel flag index domains data
      (witnessEq cert payload _ packed literal))
  · obtain ⟨index,rfl⟩ := singletonFields fields length
    exact cases.stat β Δ c t a cert b m limit fuel payload index data literal guard held
  · have nil : fields = [] := List.length_eq_zero_iff.mp length
    subst fields
    have nontrivial := exact_OpenContextHeaderMin B β Δ a (cases.headers β Δ c t a data.source)
    have starts := weakTrans (numeral 2) a limit (successorOrder (numeral 1) a nontrivial)
      (weakTrans a m limit data.sourceBound data.withinCap)
    exact finish (exact_OpenContextEmptyLeafFuel tag B β Δ cert m limit fuel tagBound starts
      (witnessEq cert payload _ packed literal) data.funds)

#print axioms ContextRootFuelInput.move
#print axioms exact_OpenContextRootFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRootFuelProofV1
