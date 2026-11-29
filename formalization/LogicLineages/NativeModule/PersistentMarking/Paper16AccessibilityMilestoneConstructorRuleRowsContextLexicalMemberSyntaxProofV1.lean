module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowTypeFormulaSubstitutionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBinderTransportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn emb sucSubst zSubst sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open ID1Completion.InternalBinderTransportSyntaxProof (termRelabelSubst termSubstVar)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (pairAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowTypeFormulaSubstitutionProof (impSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem binarySubst {β : Type} (P : Program 2) (x y : OTerm α) (f : α → OTerm β) :
    (programGraph P (suc z) ![x,y]).subst (fun i => emb (f i)) =
      programGraph P (suc z) ![x.subst f,y.subst f] := by
  rw [programSubst,sucSubst,zSubst]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem embeddedParam {β : Type} (x : OTerm α) (j : α → β) (n s : OTerm β) :
    (x.relabel Sum.inl).subst (Sum.elim (fun a => .var (j a)) ![n,s]) = x.relabel j := by
  rw [termRelabelSubst,termRelabelAsSubst] <;> rfl

theorem memberMotiveAt {β : Type} (P A : LexicalPrograms) (ctx key : OTerm α)
    (j : α → β) (n s : OTerm β) :
    pairAt (memberMotive P A ctx key) (fun i => .var (j i)) n s =
      memberCondition P A (ctx.relabel j) (key.relabel j) n s := by
  simp only [pairAt,memberMotive,memberCondition,lexicalPresent,memberGraph,impSubst,binarySubst,embeddedParam] <;> rfl

theorem lexicalPresentRename {β : Type} (P : LexicalPrograms) (ctx raw : OTerm α) (j : α → β) :
    (lexicalPresent P ctx raw).relabel j = lexicalPresent P (ctx.relabel j) (raw.relabel j) := by
  simp only [lexicalPresent,programRename,sucRelabel,zRelabel,binaryInputsRename]

theorem memberConditionRename {β : Type} (P A : LexicalPrograms) (ctx key n s : OTerm α) (j : α → β) :
    (memberCondition P A ctx key n s).relabel j =
      memberCondition P A (ctx.relabel j) (key.relabel j) (n.relabel j) (s.relabel j) := by
  change ((memberGraph s key).relabel j).imp
    (((lexicalPresent A ctx n).relabel j).imp ((lexicalPresent P ctx key).relabel j)) = _
  simp only [memberCondition,graphRename,lexicalPresentRename]

theorem lexicalPresentIntro (P : LexicalPrograms) (ctx raw ty : OTerm α)
    (seen : D B Γ (lexicalReport P ctx raw ty)) : D B Γ (lexicalPresent P ctx raw) :=
  successorBranchIntro (lexicalBase P) (constantZero 2) (constantOne 2)
    (suc z) ty ![ctx,raw] seen (oneConstantValue ![ctx,raw])

theorem lexicalPresentCases (P : LexicalPrograms) (ctx raw : OTerm α) (goal : Formula α)
    (held : D B Γ (lexicalPresent P ctx raw))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ty : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalReport P (ctx.relabel j) (raw.relabel j) ty) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply optionGraphCases (lexicalBase P) ![ctx,raw] goal
  · intro β j Δ keep zero
    rw [binaryInputsRename] at zero
    have live := renameInto held j Δ keep
    simp only [lexicalPresent,programRename,sucRelabel,zRelabel,binaryInputsRename] at live
    let xs : Fin 2 → OTerm β := ![ctx.relabel j,raw.relabel j]
    have no := zeroBranchElim (lexicalBase P) (constantZero 2) (constantOne 2) (suc z) xs zero live
    obtain ⟨bad⟩ := valueUnique (constantZero 2) (suc z) z xs no (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ ty keep positive
    rw [binaryInputsRename] at positive
    exact use β j Δ ty keep positive

theorem moveLexicalPresent (P : LexicalPrograms) (ctx raw dest : OTerm α)
    (same : D B Γ (eqn raw dest)) (held : D B Γ (lexicalPresent P ctx raw)) :
    D B Γ (lexicalPresent P ctx dest) := by
  unfold lexicalPresent programGraph at held ⊢
  apply graphInputTransport B α 2 Γ
    (OrdinaryArithmetic.graphFormula (branch (lexicalBase P) (constantZero 2) (constantOne 2)))
    (suc z) ![ctx,raw] ![ctx,dest] _ held
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl ctx⟩ (Fin.cases same (fun j => Fin.elim0 j)) i

#print axioms lexicalPresentIntro
#print axioms lexicalPresentCases
#print axioms moveLexicalPresent
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberSyntaxProofV1
