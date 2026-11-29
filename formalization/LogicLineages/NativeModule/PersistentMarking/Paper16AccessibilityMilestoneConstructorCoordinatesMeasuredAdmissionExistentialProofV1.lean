module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalFiniteBlocksProof
  (actualFiniteExistentialIntroduction actualFiniteExistentialElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalStrongInductionSyntaxProof (belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb eqn bindEmbedding varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1 (MeasuredTerm MeasuredArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
  (measuredMotiveAt measuredExistsSubst measuredWitness)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem introduce (F : Program 1) (s : Settings) (term : Bool) (raw : OTerm α)
    (values : Fin 6 → OTerm α) (reports : D B Γ (measuredPayload F s term raw values)) :
    D B Γ (measuredExists F s term raw) := by
  apply actualFiniteExistentialIntroduction B α 6 Γ (measuredMatrix F s term raw) (fun i => emb (values i))
  rw [measuredWitness]
  exact reports

theorem introduceMeasuredTerm (F : Program 1) (s : Settings) (raw m d w state terms args : OTerm α)
    (reports : MeasuredTerm F s B Γ raw m d w state terms args) : D B Γ (measuredExists F s true raw) :=
  introduce F s true raw ![m,d,w,state,terms,args]
    (andI reports.measure (andI reports.pair (andI reports.grammar.observedScope reports.grammar.ownKey)))

theorem introduceMeasuredArgs (F : Program 1) (s : Settings) (raw m d w state terms args : OTerm α)
    (reports : MeasuredArgs F s B Γ raw m d w state terms args) : D B Γ (measuredExists F s false raw) :=
  introduce F s false raw ![m,d,w,state,terms,args]
    (andI reports.measure (andI reports.pair (andI reports.grammar.scope reports.grammar.hit)))

private theorem consume (F : Program 1) (s : Settings) (term : Bool) (raw : OTerm α) (goal : Formula α)
    (actual : D B Γ (measuredExists F s term raw))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (values : Fin 6 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (measuredPayload F s term (raw.relabel j) values) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let j : α → α ⊕ Fin 6 := Sum.inl
  let values : Fin 6 → OTerm (α ⊕ Fin 6) := fun i => .var (.inr i)
  let row := measuredMatrix F s term raw
  let Δ := row :: Γ.map (fun f => f.relabel j)
  apply actualFiniteExistentialElimination B α 6 Γ row goal actual
  have keep (f : Formula α) (mem : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩)
  have reports : D B Δ row := hyp
  exact next (α ⊕ Fin 6) j Δ values keep reports

theorem consumeMeasuredTerm (F : Program 1) (s : Settings) (raw : OTerm α) (goal : Formula α)
    (actual : D B Γ (measuredExists F s true raw))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ (raw.relabel j) m d w state terms args → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply consume F s true raw goal actual
  intro β j Δ values keep reports
  have pair := andL (andR reports)
  have measure := andL reports
  have scope := andL (andR (andR reports))
  have hit := andR (andR (andR reports))
  exact next β j Δ (values 0) (values 1) (values 2) (values 3) (values 4) (values 5)
    keep ⟨measure,pair,⟨scope,hit⟩⟩

theorem consumeMeasuredArgs (F : Program 1) (s : Settings) (raw : OTerm α) (goal : Formula α)
    (actual : D B Γ (measuredExists F s false raw))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredArgs F s B Δ (raw.relabel j) m d w state terms args → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply consume F s false raw goal actual
  intro β j Δ values keep reports
  have pair := andL (andR reports)
  have measure := andL reports
  have scope := andL (andR (andR reports))
  have hit := andR (andR (andR reports))
  exact next β j Δ (values 0) (values 1) (values 2) (values 3) (values 4) (values 5)
    keep ⟨measure,pair,⟨scope,hit⟩⟩

theorem transportMeasured (F : Program 1) (s : Settings) (term : Bool) (raw key : OTerm α)
    (equal : D B Γ (eqn raw key)) (reports : D B Γ (measuredExists F s term raw)) :
    D B Γ (measuredExists F s term key) := by
  obtain ⟨eq⟩ := equal
  obtain ⟨held⟩ := reports
  have moved := Derivation.equalityElimination (measuredExists F s term (.var (.inr (0 : Fin 1))))
    (emb raw) (emb key) eq
  simp only [instantiate,bindEmbedding,measuredExistsSubst,varBind] at moved
  exact ⟨moved held⟩

theorem earlierMeasured (F : Program 1) (s : Settings) (TermGuard ArgsGuard : Program 1)
    (raw child : OTerm α) (smaller : D B Γ (ltF child raw))
    (previous : D B Γ (measuredBelow F s TermGuard ArgsGuard raw)) :
    D B Γ (atRaw F s TermGuard ArgsGuard child) := by
  obtain ⟨older⟩ := previous
  obtain ⟨lower⟩ := smaller
  have atChild := Derivation.universalElimination (emb child) older
  change Derivation B Γ (instantiate ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp
    (measureMotive F s TermGuard ArgsGuard)) (emb child)) at atChild
  rw [belowElimSyntax,measuredMotiveAt] at atChild
  exact ⟨Derivation.implicationElimination atChild lower⟩

#print axioms introduceMeasuredTerm
#print axioms introduceMeasuredArgs
#print axioms consumeMeasuredTerm
#print axioms consumeMeasuredArgs
#print axioms transportMeasured
#print axioms earlierMeasured

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
