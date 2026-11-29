module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaExtensionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBinderTransportSyntaxProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalListInductionSyntaxProof (allBlockRename)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind suc sucSubst sucRelabel z zRelabel zSubst)
open ID1Completion.InternalAdditionLawsProof (add addSubst impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalBetaExtensionSyntaxProof (impRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

attribute [local irreducible] programGraph

def runPremises (Decl : Program 1) (binders : OTerm α) (v : Fin 8 → OTerm α) : Formula α :=
  statLambdaWrapGraph (v 0) binders (v 2) ⊓
    (statLambdaWrapGraph (v 1) binders (v 3) ⊓
      (unary poolLength (v 4) binders ⊓
        (statTerminalPair Decl (v 2) (v 3) ⊓
          (consGraph (v 6) (v 0) (v 1) ⊓ consGraph (v 7) (v 2) (v 3)))))
def runClause (Decl : Program 1) (binders : OTerm α) (v : Fin 8 → OTerm α) : Formula α :=
  (runPremises Decl binders v).imp (programGraph statPeelIterate (v 7) ![add (v 4) (v 5),v 6])
def runMatrix (Decl : Program 1) (binders : OTerm α) : Formula (α ⊕ Fin 8) :=
  runClause Decl (binders.relabel Sum.inl) (fun i => .var (.inr i))
def runRow (Decl : Program 1) (binders : OTerm α) : Formula α := allBlock (runMatrix Decl binders)
def runMotive (Decl : Program 1) : Formula (α ⊕ Fin 1) := runRow Decl (.var (.inr 0))

private theorem pairSubst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
private theorem consSubst {α β : Type} (out a b : OTerm α) (ts : α → OTerm β) :
    (consGraph out a b).subst (fun i => emb (ts i)) = consGraph (out.subst ts) (a.subst ts) (b.subst ts) := by
  simp only [consGraph,programSubst,consTermSubst,emptySubst]
private theorem wrapSubst {α β : Type} (out bs a : OTerm α) (ts : α → OTerm β) :
    (statLambdaWrapGraph out bs a).subst (fun i => emb (ts i)) =
      statLambdaWrapGraph (out.subst ts) (bs.subst ts) (a.subst ts) := by
  simp only [statLambdaWrapGraph,recGraph,programSubst,consTermSubst,emptySubst]
private theorem orRename {α β : Type} (p q : Formula α) (j : α → β) :
    (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j := rfl
private theorem orSubst {α β : Type} (p q : Formula α) (ts : α → OTerm β) :
    (p ⊔ q).subst (fun i => emb (ts i)) =
      p.subst (fun i => emb (ts i)) ⊔ q.subst (fun i => emb (ts i)) := rfl
theorem terminalRename {α β : Type} (Decl : Program 1) (a b : OTerm α) (j : α → β) :
    (statTerminalPair Decl a b).relabel j = statTerminalPair Decl (a.relabel j) (b.relabel j) := by
  simp only [statTerminalPair,orRename,Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]
private theorem terminalSubst {α β : Type} (Decl : Program 1) (a b : OTerm α) (ts : α → OTerm β) :
    (statTerminalPair Decl a b).subst (fun i => emb (ts i)) =
      statTerminalPair Decl (a.subst ts) (b.subst ts) := by
  simp only [statTerminalPair,orSubst,Accepted,programSubst,pairSubst,sucSubst,zSubst]
private theorem premisesSubst {α β : Type} (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α)
    (ts : α → OTerm β) :
    (runPremises Decl bs v).subst (fun i => emb (ts i)) =
      runPremises Decl (bs.subst ts) (fun i => (v i).subst ts) := by
  simp only [runPremises,conjunctionSubst,wrapSubst,unarySubst,terminalSubst,consSubst]
theorem runPremisesRename {α β : Type} (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α) (j : α → β) :
    (runPremises Decl bs v).relabel j = runPremises Decl (bs.relabel j) (fun i => (v i).relabel j) := by
  rw [formulaRelabelAsSubst]
  change (runPremises Decl bs v).subst (fun i => emb (.var (j i))) = _
  rw [premisesSubst]
  simp only [← termRelabelAsSubst]
theorem runClauseSubst {α β : Type} (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α)
    (ts : α → OTerm β) :
    (runClause Decl bs v).subst (fun i => emb (ts i)) =
      runClause Decl (bs.subst ts) (fun i => (v i).subst ts) := by
  simp only [runClause,impSubst,premisesSubst,programSubst,pairSubst,addSubst]
theorem runClauseRename {α β : Type} (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α) (j : α → β) :
    (runClause Decl bs v).relabel j = runClause Decl (bs.relabel j) (fun i => (v i).relabel j) := by
  rw [formulaRelabelAsSubst]
  change (runClause Decl bs v).subst (fun i => emb (.var (j i))) = _
  rw [runClauseSubst]
  simp only [← termRelabelAsSubst]
theorem runRowSubst {α β : Type} (Decl : Program 1) (bs : OTerm α) (ts : α → OTerm β) :
    (runRow Decl bs).subst (fun i => emb (ts i)) = runRow Decl (bs.subst ts) := by
  unfold runRow runMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [runClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem runRowRename {α β : Type} (Decl : Program 1) (bs : OTerm α) (j : α → β) :
    (runRow Decl bs).relabel j = runRow Decl (bs.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (runRow Decl bs).subst (fun i => emb (.var (j i))) = _
  rw [runRowSubst]
  simp only [← termRelabelAsSubst]
theorem runMotiveCode {α : Type} (Decl : Program 1) (bs : OTerm α) :
    atCode (runMotive Decl) bs = runRow Decl bs := by
  rw [atCode,instantiate,bindEmbedding]
  change (runRow Decl (FirstOrder.Language.Term.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))).subst _ = _
  rw [runRowSubst]
  simp only [varBind]
theorem runMotiveIndex {α : Type} (Decl : Program 1) (i : Fin 3) :
    atIndex (runMotive (α:=α) Decl) i = runRow Decl (.var (.inr i)) := by
  unfold atIndex runMotive
  rw [runRowRename]
  rfl
private theorem runMatrixWitness {α : Type} (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α) :
    (runMatrix Decl bs).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) = runClause Decl bs v := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun i => emb (Sum.elim FirstOrder.Language.Term.var v i)) := by
    funext i
    cases i <;> rfl
  rw [he]
  simp only [runMatrix,runClauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem runRowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α) (held : D B Γ (runRow Decl bs)) :
    D B Γ (runClause Decl bs v) := by
  have got := actualFiniteUniversalElimination B α 8 Γ (runMatrix Decl bs) (fun i => emb (v i)) held
  rw [runMatrixWitness] at got
  exact got
theorem runRowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Decl : Program 1) (bs : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 8 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (runClause Decl (bs.relabel j) v)) :
    D B Γ (runRow Decl bs) := by
  unfold runRow
  apply actualFiniteUniversalIntroduction B α 8 Γ
  let j : α → α ⊕ Fin 8 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact use (α ⊕ Fin 8) j Δ (fun i => .var (.inr i)) (fun f h => List.mem_map.mpr ⟨f,h,rfl⟩)
#print axioms runRowUse
#print axioms runRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroSyntaxProofV1
