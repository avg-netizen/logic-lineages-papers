module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename parserRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1 (requirementAppend)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
  (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
  (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1
  (exact_OpenLexicalJoinReport exact_OpenLexicalJoinHolds)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1

attribute [local irreducible] programGraph

private theorem renameData {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)}
    (P : LexicalPrograms) (ctx raw ty parsed need : OTerm α) (j : α → β)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (reports : lexicalData B Γ P ctx raw ty parsed need) :
    lexicalData B Δ P (ctx.relabel j) (raw.relabel j) (ty.relabel j) (parsed.relabel j) (need.relabel j) := by
  obtain ⟨s,a,t,k,p,h⟩ := reports
  have s' := renameInto s j Δ keep
  have a' := renameInto a j Δ keep
  have t' := renameInto t j Δ keep
  have k' := renameInto k j Δ keep
  have p' := renameInto p j Δ keep
  have h' := renameInto h j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at s' a' t' k'
  simp only [parserRename,sucRelabel] at p'
  simp only [requirementsHold,graph2Rename,sucRelabel,zRelabel] at h'
  exact ⟨s',a',t',k',p',h'⟩

set_option maxHeartbeats 790000 in
theorem exact_OpenLexicalTypedJoin : OpenLexicalTypedJoin := by
  intro left right parent B α Γ ctx rawLeft leftTy rawRight rightTy rawParent parentTy l r build
  let goal := lexicalReport parent ctx rawParent parentTy
  apply exact_OpenLexicalIntrinsicCases B α Γ left.syntaxGuard left.annotation left.admission
    left.requirements ctx rawLeft leftTy goal l
  intro β j Δ lParsed lNeed keep leftData
  have r' := renameInto r j Δ keep
  simp only [lexicalReport,lexicalWindowReport,graph2Rename,sucRelabel] at r'
  apply exact_OpenLexicalIntrinsicCases B β Δ right.syntaxGuard right.annotation right.admission
    right.requirements (ctx.relabel j) (rawRight.relabel j) (rightTy.relabel j) (goal.relabel j) r'
  intro γ k Θ rParsed rNeed stay rightData
  let n := k ∘ j
  have both : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  rw [formulaRelabelComposition]
  apply programCases append ![lNeed.relabel k,rNeed] (goal.relabel n)
  intro δ m Ξ joined retain actual
  rw [binaryInputsRename] at actual
  let all := m ∘ n
  let jLeft := m ∘ k
  let L := lNeed.relabel jLeft
  let R := rNeed.relabel m
  let c := ctx.relabel all
  have full : ∀ f ∈ Γ, f.relabel all ∈ Ξ := by
    intro f mem
    simpa only [all,formulaRelabelComposition] using retain _ (both f mem)
  have earlier : ∀ f ∈ Δ, f.relabel jLeft ∈ Ξ := by
    intro f mem
    simpa only [jLeft,formulaRelabelComposition] using retain _ (stay f mem)
  have left' := renameData left (ctx.relabel j) (rawLeft.relabel j) (leftTy.relabel j)
    lParsed lNeed jLeft earlier leftData
  have right' := renameData right ((ctx.relabel j).relabel k) ((rawRight.relabel j).relabel k)
    ((rightTy.relabel j).relabel k) rParsed rNeed m retain rightData
  simp only [all,n,jLeft,Term.relabel_relabel,Function.comp_assoc] at left' right'
  have known : D B Ξ (requirementAppend L R joined) := by
    have tape : (Fin.cons L (Fin.cons R Fin.elim0) : Fin 2 → OTerm δ) = ![L,R] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t)) i
    change D B Ξ (programGraph append joined (Fin.cons L (Fin.cons R Fin.elim0)))
    rw [tape]
    simpa only [L,R,jLeft,Term.relabel_relabel] using actual
  have packed := (exact_OpenLexicalJoinReport B δ Ξ L R joined).mpr known
  have typedL : lexicalData B Ξ left c (rawLeft.relabel all) (leftTy.relabel all) (lParsed.relabel jLeft) L :=
    by simpa only [c,all,n,L,Term.relabel_relabel,Function.comp_assoc] using left'
  have typedR : lexicalData B Ξ right c (rawRight.relabel all) (rightTy.relabel all) (rParsed.relabel m) R :=
    by simpa only [c,all,n,R,Term.relabel_relabel,Function.comp_assoc] using right'
  have typed := (exact_OpenLexicalJoinHolds B δ Ξ L R joined c packed).mpr
    (andIntro typedL.2.2.2.2.2 typedR.2.2.2.2.2)
  obtain ⟨⟨valid,admittedRaw,annotation⟩,req⟩ :=
    build δ all Ξ (lParsed.relabel jLeft) (rParsed.relabel m) L R joined full typedL typedR packed
  simp only [goal,lexicalReport,lexicalWindowReport,graph2Rename,sucRelabel,
    formulaRelabelComposition,Term.relabel_relabel]
  exact exact_OpenLexicalIntrinsicIntro B δ Ξ parent.syntaxGuard parent.annotation parent.admission
    parent.requirements c (rawParent.relabel all) (parentTy.relabel all) (lParsed.relabel jLeft)
    joined ⟨valid,admittedRaw,annotation,req,typedL.2.2.2.2.1,typed⟩

#print axioms exact_OpenLexicalTypedJoin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1
