module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationPathLiftSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceSyntaxV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (existsEmbeddedSubst liftTermSubst liftTerms programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc sucSubst bindEmbedding varBind liftBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (tripleInputsSubst)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldInductionTargets (atCode atIndex)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2

attribute [local irreducible] programGraph

variable {α β : Type}

private theorem parserSubst (out raw : OTerm α) (σ : α → OTerm β) :
    (parserGraph out raw).subst (fun a => emb (σ a)) =
      parserGraph (out.subst σ) (raw.subst σ) := by
  unfold parserGraph
  rw [programSubst]
  congr 1
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

theorem occurrenceSubst (p : Program 3) (input depth source key : OTerm α) (σ : α → OTerm β) :
    (occurrence p input depth source key).subst (fun a => emb (σ a)) =
      occurrence p (input.subst σ) (depth.subst σ) (source.subst σ) (key.subst σ) := by
  simp only [occurrence,existsEmbeddedSubst,occurrenceBody,conjunctionSubst,memberSubst,
    programSubst,tripleInputsSubst,sucSubst,liftTermSubst] <;> rfl

theorem occurrenceRename (p : Program 3) (input depth source key : OTerm α) (j : α → β) :
    (occurrence p input depth source key).relabel j =
      occurrence p (input.relabel j) (depth.relabel j) (source.relabel j) (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (occurrence p input depth source key).subst (fun a => emb (.var (j a))) = _
  simp only [occurrenceSubst,← termRelabelAsSubst]

theorem occurrenceWitness (p : Program 3) (input depth source key seed : OTerm α) :
    instantiate (occurrenceBody p input depth source key) (emb seed) =
      (memberGraph source seed ⊓ programGraph (singletonMatrixValue p) (suc key) ![input,depth,seed]) := by
  rw [instantiate,bindEmbedding]
  simp only [occurrenceBody,conjunctionSubst,memberSubst,programSubst,tripleInputsSubst,
    sucSubst,liftBind,varBind]

theorem atReportsSubst (p : Program 3) (input depth raw key source output mapped : OTerm α)
    (σ : α → OTerm β) :
    (atReports p input depth raw key source output mapped).subst (fun a => emb (σ a)) =
      atReports p (input.subst σ) (depth.subst σ) (raw.subst σ) (key.subst σ)
        (source.subst σ) (output.subst σ) (mapped.subst σ) := by
  simp only [atReports,observations,impSubst,conjunctionSubst,parserSubst,programSubst,
    tripleInputsSubst,memberSubst,sucSubst,occurrenceSubst]

private theorem everyReportSubst (p : Program 3) (input depth raw key : OTerm α) (σ : α → OTerm β) :
    (everyReport p input depth raw key).subst (fun a => emb (σ a)) =
      everyReport p (input.subst σ) (depth.subst σ) (raw.subst σ) (key.subst σ) := by
  unfold everyReport reportBody
  rw [allBlockSubst,liftedEmbedding,atReportsSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

theorem everyReportRename (p : Program 3) (input depth raw key : OTerm α) (j : α → β) :
    (everyReport p input depth raw key).relabel j =
      everyReport p (input.relabel j) (depth.relabel j) (raw.relabel j) (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (everyReport p input depth raw key).subst (fun a => emb (.var (j a))) = _
  simp only [everyReportSubst,← termRelabelAsSubst]

theorem reportWitness (p : Program 3) (input depth raw key source output mapped : OTerm α) :
    (reportBody p input depth raw key).subst
      (Sum.elim Term.var (fun i => emb (![source,output,mapped] i))) =
      atReports p input depth raw key source output mapped := by
  have args : (Sum.elim Term.var (fun i => emb (![source,output,mapped] i))) =
      (fun a => emb (Sum.elim Term.var ![source,output,mapped] a)) := by
    funext a
    cases a <;> rfl
  rw [reportBody,args,atReportsSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr] <;> rfl

theorem motiveAtCode (p : Program 3) (input depth key raw : OTerm α) :
    atCode (motive p input depth key) raw = everyReport p input depth raw key := by
  rw [atCode,instantiate,bindEmbedding,motive,everyReportSubst]
  simp only [liftBind,varBind]

theorem motiveAtIndex (p : Program 3) (input depth key : OTerm α) (index : Fin 3) :
    atIndex (motive p input depth key) index =
      everyReport p (input.relabel Sum.inl) (depth.relabel Sum.inl) (.var (.inr index)) (key.relabel Sum.inl) := by
  rw [atIndex,motive,everyReportRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceSyntaxV2
