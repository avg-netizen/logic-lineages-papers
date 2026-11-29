module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBodyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof

/-! Frozen target SHA-256 `9711d19897f5edcf8ae17658f0e24380dfc342a8b680959965e8a258039b0d57`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowInstantiate)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc emb eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionHeadsProofV1
  (admittedType admittedHead admittedArrow measuredNamed measuredBottom measuredOrdinary measuredNumbered)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBodyProofV1
  (measuredLambda measuredAux measuredArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
  (measuredExistsRename measuredBelowRename measuredMotiveAt measuredMotiveLift)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1 (transportMeasured)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralAdmission structuralArgsAdmission)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp impI wk)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem retapeBelow (F : Program 1) (s : Settings) (T A : Program 1)
    (raw key : OTerm α) (equal : D B Γ (eqn raw key))
    (earlier : D B Γ (measuredBelow F s T A raw)) : D B Γ (measuredBelow F s T A key) := by
  let form : Formula (α ⊕ Fin 1) := below (lift (measureMotive F s T A)) (.var (.inr 0))
  have use (p : OTerm α) : instantiate form (emb p) = measuredBelow F s T A p :=
    belowInstantiate (measureMotive F s T A) p
  obtain ⟨eq⟩ := equal
  obtain ⟨before⟩ := earlier
  have src : Derivation B Γ (instantiate form (emb raw)) := by
    rw [use]
    exact before
  have dst := Derivation.equalityElimination form (emb raw) (emb key) eq src
  exact ⟨by simpa only [use] using dst⟩

private theorem packedTerm (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (tag arity : Nat) (fs : List (OTerm α)) (kind : (tag,arity) ∈ layout)
    (len : fs.length = arity) (included : GrammarTypeInclusion s) :
    let raw := rawCons (numeral tag) (packedBody fs)
    D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) raw) →
    D B Γ (valid (structuralAdmission s Ann TV HV) raw) →
    D B Γ (measuredExists F s true raw) := by
  dsimp only
  intro prior admitted
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at kind
  rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases fs with _ | ⟨t,_ | ⟨i,_ | ⟨extra,more⟩⟩⟩
    all_goals try simp at len
    exact measuredNamed F s Ann TV HV false t i included admitted
  · rcases fs with _ | ⟨t,_ | ⟨i,_ | ⟨extra,more⟩⟩⟩
    all_goals try simp at len
    exact measuredNamed F s Ann TV HV true t i included admitted
  · rcases fs with _ | ⟨t,_ | ⟨body,_ | ⟨extra,more⟩⟩⟩
    all_goals try simp at len
    exact measuredLambda F s Ann TV HV t body included prior admitted
  · rcases fs with _ | ⟨ty,_ | ⟨extra,more⟩⟩
    all_goals try simp at len
    exact measuredBottom F s Ann TV HV ty included admitted
  · rcases fs with _ | ⟨h,_ | ⟨a,_ | ⟨extra,more⟩⟩⟩
    all_goals try simp at len
    exact measuredOrdinary F s Ann TV HV h a prior admitted
  · rcases fs with _ | ⟨h,_ | ⟨t,_ | ⟨k,_ | ⟨l,_ | ⟨r,_ | ⟨extra,more⟩⟩⟩⟩⟩⟩
    all_goals try simp at len
    exact measuredNumbered F s Ann TV HV h t k l r included prior admitted
  · rcases fs with _ | ⟨d,_ | ⟨c,_ | ⟨f,_ | ⟨a,_ | ⟨extra,more⟩⟩⟩⟩⟩
    all_goals try simp at len
    exact measuredAux F s Ann TV HV d c f a included prior admitted

private theorem termStep (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (raw : OTerm α) (included : GrammarTypeInclusion s)
    (earlier : D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) raw))
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) raw)) :
    D B Γ (measuredExists F s true raw) := by
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  have shape := exact_GuardHeaders Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ raw accepted
  apply exact_OpenCoverOriginalHeaderCases T layout B α Γ raw (measuredExists F s true raw) accepted shape
  intro tag arity member β j Δ fields keep len _ same _ held
  rw [measuredExistsRename]
  let q := raw.relabel j
  let key := rawCons (numeral tag) (packedBody fields)
  have old := renameInto earlier j Δ keep
  rw [measuredBelowRename] at old
  have smaller := retapeBelow F s T A q key same old
  have read := headTransport T (suc z) q key Fin.elim0 same held
  have measured := packedTerm F s Ann TV HV tag arity fields member len included smaller read
  exact transportMeasured F s true key q (same.map symm) measured

set_option maxHeartbeats 1200000 in
theorem exact_OpenConstructorMeasuredAdmission : OpenConstructorMeasuredAdmission := by
  intro F s Ann TV HV included B α Γ raw
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  let θ : Formula (α ⊕ Fin 1) := measureMotive F s T A
  let q : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have step : D B (below (lift θ) q :: Γ.map weaken) θ := by
    change D B (below (lift (measureMotive F s T A)) q :: Γ.map weaken) (atRaw F s T A q)
    rw [measuredMotiveLift]
    let Δ := measuredBelow F s T A q :: Γ.map weaken
    have before : D B Δ (measuredBelow F s T A q) := hyp
    apply andI
    · apply impI
      exact termStep F s Ann TV HV q included (wk before) hyp
    · apply impI
      exact measuredArgs F s Ann TV HV q (wk before) hyp
  obtain ⟨all⟩ := strongInduction θ step
  have actual := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (measureMotive F s T A) (emb raw)) at actual
  rw [measuredMotiveAt] at actual
  exact ⟨actual⟩

#print axioms exact_OpenConstructorMeasuredAdmission

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionProofV1
