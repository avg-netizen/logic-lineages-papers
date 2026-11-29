module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst zSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (matrixFusionInputsSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

attribute [local irreducible] programGraph

private theorem oneInputSubst {α β : Type} (a : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![a] : Fin 1 → OTerm α) i).subst ts) = ![a.subst ts] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem fourInputsSubst {α β : Type} (a b c d : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 4 => ((![a,b,c,d] : Fin 4 → OTerm α) i).subst ts) =
      ![a.subst ts,b.subst ts,c.subst ts,d.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

private theorem imageSubst {α β : Type} (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw input depth src dst ty parsed out : OTerm α) (ts : α → OTerm β) :
    (lexicalMatrixImage P C G term raw input depth src dst ty parsed out).subst (fun a => emb (ts a)) =
      lexicalMatrixImage P C G term (raw.subst ts) (input.subst ts) (depth.subst ts)
        (src.subst ts) (dst.subst ts) (ty.subst ts) (parsed.subst ts) (out.subst ts) := by
  cases term <;> simp only [lexicalMatrixImage,matrixContextAt,lexicalReport,lexicalWindowReport,
    matrixColumnReport,parserGraph,graph2,Bool.false_eq_true,if_false,if_true,
    impSubst,conjunctionSubst,programSubst,oneInputSubst,consTermSubst,emptySubst,
    matrixFusionInputsSubst,fourInputsSubst,zSubst,sucSubst]

theorem lexicalMatrixImageRename {α β : Type} (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw input depth src dst ty parsed out : OTerm α) (j : α → β) :
    (lexicalMatrixImage P C G term raw input depth src dst ty parsed out).relabel j =
      lexicalMatrixImage P C G term (raw.relabel j) (input.relabel j) (depth.relabel j)
        (src.relabel j) (dst.relabel j) (ty.relabel j) (parsed.relabel j) (out.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalMatrixImage P C G term raw input depth src dst ty parsed out).subst
      (fun a => emb (.var (j a))) = _
  rw [imageSubst]
  simp only [← termRelabelAsSubst]

private theorem bodySubst {α β : Type} (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw : OTerm α) (ts : α → OTerm β) :
    (allBlock (lexicalMatrixBody P C G term raw)).subst (fun a => emb (ts a)) =
      allBlock (lexicalMatrixBody P C G term (raw.subst ts)) := by
  rw [allBlockSubst,liftedEmbedding]
  simp only [lexicalMatrixBody,imageSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atSubst {α β : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw : OTerm α) (ts : α → OTerm β) :
    (lexicalMatrixAt s F Decl DA R TV HV C G raw).subst (fun a => emb (ts a)) =
      lexicalMatrixAt s F Decl DA R TV HV C G (raw.subst ts) := by
  simp only [lexicalMatrixAt,conjunctionSubst,bodySubst]

theorem lexicalMatrixAtRename {α β : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw : OTerm α) (j : α → β) :
    (lexicalMatrixAt s F Decl DA R TV HV C G raw).relabel j =
      lexicalMatrixAt s F Decl DA R TV HV C G (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalMatrixAt s F Decl DA R TV HV C G raw).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem lexicalMatrixBelowRename {α β : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw : OTerm α) (j : α → β) :
    (lexicalMatrixBelow s F Decl DA R TV HV C G raw).relabel j =
      lexicalMatrixBelow s F Decl DA R TV HV C G (raw.relabel j) := by
  unfold lexicalMatrixBelow
  rw [belowRename]
  unfold lexicalMatrixPredicate
  rw [lexicalMatrixAtRename]
  rfl

private theorem predicateInstantiate {α : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw : OTerm α) :
    instantiate (lexicalMatrixPredicate s F Decl DA R TV HV C G) (emb raw) =
      lexicalMatrixAt s F Decl DA R TV HV C G raw := by
  rw [lexicalMatrixPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift {α : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) :
    lift (lexicalMatrixPredicate s F Decl DA R TV HV C G (α := α)) =
      lexicalMatrixPredicate s F Decl DA R TV HV C G (α := α ⊕ Fin 1) := by
  unfold lift lexicalMatrixPredicate
  rw [lexicalMatrixAtRename]
  rfl

private theorem matrixWitness {α : Type} (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw : OTerm α) (v : Fin 7 → OTerm α) :
    (lexicalMatrixBody P C G term raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    lexicalMatrixImage P C G term raw (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [lexicalMatrixBody,imageSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LexicalMatrixBodyIntro (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 7 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalMatrixImage P C G term (raw.relabel j)
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))) :
    D B Γ (allBlock (lexicalMatrixBody P C G term raw)) := by
  let β := α ⊕ Fin 7
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 7 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 7 Γ (lexicalMatrixBody P C G term raw) (step β j Δ v keep)

theorem exact_LexicalMatrixAtUse (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (term : Bool) (raw : OTerm α) (v : Fin 7 → OTerm α)
    (held : D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw)) :
    D B Γ (lexicalMatrixImage (matrixLexicalPrograms s F Decl DA R TV HV term) C G term raw
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  let P := matrixLexicalPrograms s F Decl DA R TV HV term
  have part : D B Γ (allBlock (lexicalMatrixBody P C G term raw)) := by
    cases term
    · exact andRight held
    · exact andLeft held
  obtain ⟨d⟩ := elimination B α 7 Γ (lexicalMatrixBody P C G term raw) (fun i => emb (v i)) part
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_LexicalMatrixEarlier (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw)) :
    D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have chosen := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (lexicalMatrixPredicate s F Decl DA R TV HV C G))
      (emb child)) at chosen
  rw [belowElimSyntax,predicateInstantiate] at chosen
  exact ⟨Derivation.implicationElimination chosen before⟩

theorem exact_LexicalMatrixInduction (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3)
    (step : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
      D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) →
      D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw))
    (raw : OTerm α) :
    D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw) := by
  let θ : Formula (α ⊕ Fin 1) := lexicalMatrixPredicate s F Decl DA R TV HV C G
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (lexicalMatrixPredicate s F Decl DA R TV HV C G (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (lexicalMatrixAt s F Decl DA R TV HV C G (.var (.inr 0)))
    rw [predicateLift]
    exact step B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (lexicalMatrixPredicate s F Decl DA R TV HV C G) (emb raw)) at result
  rw [predicateInstantiate] at result
  exact ⟨result⟩

#print axioms lexicalMatrixImageRename
#print axioms lexicalMatrixAtRename
#print axioms lexicalMatrixBelowRename
#print axioms exact_LexicalMatrixBodyIntro
#print axioms exact_LexicalMatrixAtUse
#print axioms exact_LexicalMatrixEarlier
#print axioms exact_LexicalMatrixInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
