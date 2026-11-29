module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderDropProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof

/-! Frozen target 16f53d18. The original positive drop graph supplies the
same symbolic suffix through the object induction. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectIndexProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst liftNext varNext)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalRawListRecursion (drop)
open ID1Completion.InternalRawListRecursionSupportProof (dropZero)
open ID1Completion.InternalRawListRecursionSyntaxProof
  (dropGraph dropRename programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight strictWeakTrans)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm natInduction sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn z suc zRelabel sucRelabel sucSubst bindEmbedding liftBind varBind nextEmbedding)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderDropProof (dropNil dropConsBackward)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1 (exact_OpenDenseConsBounds)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andR hyp impI mp wk)
open Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private def rowBody (index : OTerm α) : Formula (α ⊕ Fin 2) :=
  let i := index.relabel Sum.inl
  let raw : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let tail : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  (dropGraph (suc tail) i raw).imp (ltF i raw)

private def rowAt (index : OTerm α) : Formula α :=
  allBlock (rowBody index)

private theorem rowAtSubst (index : OTerm α) (ts : α → OTerm β) :
    (rowAt index).subst (fun n => emb (ts n)) = rowAt (index.subst ts) := by
  unfold rowAt rowBody
  rw [allBlockSubst,liftedEmbedding,impSubst]
  simp only [dropGraph,programSubst,consTermSubst,emptySubst,sucSubst,
    ID1Completion.InternalQuotientComparisonSyntaxProof.orderSubst,liftSubst,Term.subst,Sum.elim_inr]

private theorem rowAtRename (index : OTerm α) (j : α → β) :
    (rowAt index).relabel j = rowAt (index.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (rowAt index).subst (fun n => emb (.var (j n))) = _
  rw [rowAtSubst]
  simp only [← termRelabelAsSubst]

private theorem rowInstance (i raw tail : OTerm α) :
    (rowBody i).subst (Sum.elim FirstOrder.Language.Term.var (fun k => emb (![raw,tail] k))) =
      (dropGraph (suc tail) i raw).imp (ltF i raw) := by
  have tape : Sum.elim FirstOrder.Language.Term.var (fun k => emb (![raw,tail] k)) =
      (fun n => emb (Sum.elim FirstOrder.Language.Term.var ![raw,tail] n)) := by
    funext j
    cases j <;> rfl
  rw [tape]
  simp only [rowBody,impSubst,dropGraph,programSubst,consTermSubst,emptySubst,sucSubst,
    ID1Completion.InternalQuotientComparisonSyntaxProof.orderSubst,witnessLift,Term.subst,Sum.elim_inr]
  rfl

private theorem applyRow (i raw tail : OTerm α)
    (row : D B Γ (rowAt i)) (report : D B Γ (dropGraph (suc tail) i raw)) :
    D B Γ (ltF i raw) := by
  obtain ⟨inst⟩ := actualFiniteUniversalElimination B α 2 Γ (rowBody i)
    (fun k => emb (![raw,tail] k)) row
  rw [rowInstance] at inst
  exact mp ⟨inst⟩ report

private theorem makeRow (i : OTerm α)
    (make : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raw tail : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (dropGraph (suc tail) (i.relabel j) raw) →
      D B Δ (ltF (i.relabel j) raw)) :
    D B Γ (rowAt i) := by
  let j : α → α ⊕ Fin 2 := Sum.inl
  let raw : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let tail : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  let h := dropGraph (suc tail) (i.relabel j) raw
  let Δ := h :: Γ.map (fun f => f.relabel j)
  have keep (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  apply actualFiniteUniversalIntroduction B α 2 Γ (rowBody i)
  exact impI (make _ j Δ raw tail keep hyp)

private theorem sourcePositive (index raw tail : OTerm α)
    (report : D B Γ (dropGraph (suc tail) index raw)) :
    D B Γ ((eqn raw z).not) := by
  let assumed := eqn raw z
  have zero : D B (assumed :: Γ) (dropGraph (suc tail) index z) := by
    apply inputsTransport drop (suc tail) ![index,raw] ![index,z] _ (wk report)
    intro i
    exact Fin.cases ⟨refl _⟩ (Fin.cases (show D B (assumed :: Γ) assumed from hyp) (fun k => Fin.elim0 k)) i
  exact impI ((valueUnique drop (suc tail) z ![index,z] zero (dropNil index)).map sucNeZeroApply)

private theorem baseRow : D B Γ (rowAt z) := by
  apply makeRow z
  intro β j Δ raw tail _ report
  rw [zRelabel] at report ⊢
  obtain ⟨e⟩ := valueUnique drop (suc tail) raw ![z,raw] report (dropZero raw)
  exact ⟨orderRight z e (zeroLessSuccessor tail)⟩

private theorem successorRow (i : OTerm α) (prior : D B Γ (rowAt i)) :
    D B Γ (rowAt (suc i)) := by
  apply makeRow (suc i)
  intro β j Δ raw tail keep report
  rw [sucRelabel] at report ⊢
  let n := i.relabel j
  let goal := ltF (suc n) raw
  apply exact_OpenScratchNonzeroCases B β Δ raw goal (sourcePositive (suc n) raw tail report)
  intro γ k Ω h t stay cell
  have moved := renameInto report k Ω stay
  simp only [dropRename,sucRelabel] at moved
  have old := renameInto (renameInto prior j Δ keep) k Ω stay
  simp only [rowAtRename] at old
  let r := raw.relabel k
  let n' := n.relabel k
  let out := suc (tail.relabel k)
  have dropTail := dropConsBackward out n' r h t cell moved
  have below := applyRow n' t (tail.relabel k) old dropTail
  have stepped := successorOrder n' t below
  have decrease := andR (exact_OpenDenseConsBounds B γ Ω r h t cell)
  simp only [goal,orderRename,sucRelabel]
  exact strictWeakTrans (suc n') (suc t) r stepped (successorOrder t r decrease)

theorem exact_OpenSelectDropIndexBound : OpenSelectDropIndexBound := by
  intro B α Γ index code tail report
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let motive := rowAt n
  have instantiateAt (x : OTerm α) : instantiate motive (emb x) = rowAt x := by
    simp only [motive,n,instantiate,bindEmbedding,rowAtSubst,varBind]
  have next : successorInstance motive = rowAt (suc n) := by
    simp only [motive,n,successorInstance,nextEmbedding,rowAtSubst,varNext]
  have base : D B Γ (instantiate motive (emb z)) := (instantiateAt z).symm ▸ baseRow
  have step : D B (motive :: Γ.map weaken) (successorInstance motive) := by
    rw [next]
    exact successorRow n hyp
  obtain ⟨first⟩ := base
  obtain ⟨more⟩ := step
  have all := Derivation.universalElimination (emb index) (natInduction motive first more)
  rw [instantiateAt index] at all
  exact applyRow index code tail ⟨all⟩ report

#print axioms exact_OpenSelectDropIndexBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectIndexProofV1
