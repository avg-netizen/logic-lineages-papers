module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundSyntaxV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (allEmbeddedSubst liftTermSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalSparseFieldInductionTargets (atCode atIndex)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2

attribute [local irreducible] programGraph

variable {α β : Type}

private theorem parserSubst (code raw : OTerm α) (σ : α → OTerm β) :
    (unary parsedPayload code raw).subst (fun x => emb (σ x)) =
      unary parsedPayload (code.subst σ) (raw.subst σ) := by
  unfold unary
  rw [programSubst]
  congr 1
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem outputSubst (raw seed code : OTerm α) (σ : α → OTerm β) :
    (atOutput raw seed code).subst (fun x => emb (σ x)) =
      atOutput (raw.subst σ) (seed.subst σ) (code.subst σ) := by
  simp only [atOutput,impSubst,conjunctionSubst,memberSubst,parserSubst,orderSubst]

private theorem allOutputsSubst (raw seed : OTerm α) (σ : α → OTerm β) :
    (allOutputs raw seed).subst (fun x => emb (σ x)) =
      allOutputs (raw.subst σ) (seed.subst σ) := by
  simp only [allOutputs,allOutputsBody,allEmbeddedSubst,outputSubst,liftTermSubst] <;> rfl

theorem allOutputsRename (raw seed : OTerm α) (j : α → β) :
    (allOutputs raw seed).relabel j = allOutputs (raw.relabel j) (seed.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (allOutputs raw seed).subst (fun x => emb (.var (j x))) = _
  simp only [allOutputsSubst,← termRelabelAsSubst]

theorem instantiateOutput (raw seed code : OTerm α) :
    instantiate (allOutputsBody raw seed) (emb code) = atOutput raw seed code := by
  rw [allOutputsBody,instantiate,bindEmbedding,outputSubst]
  simp only [liftBind,varBind]

theorem motiveCode (raw seed : OTerm α) :
    atCode (motive seed) raw = allOutputs raw seed := by
  rw [atCode,instantiate,bindEmbedding]
  change (allOutputs (.var (.inr 0)) (seed.relabel Sum.inl)).subst _ = _
  simp only [allOutputsSubst,liftBind,varBind]

theorem motiveIndex (seed : OTerm α) (i : Fin 3) :
    atIndex (motive seed) i = allOutputs (.var (.inr i)) (seed.relabel Sum.inl) := by
  unfold atIndex
  change (allOutputs (.var (.inr 0)) (seed.relabel Sum.inl)).relabel _ = _
  rw [allOutputsRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundSyntaxV2
