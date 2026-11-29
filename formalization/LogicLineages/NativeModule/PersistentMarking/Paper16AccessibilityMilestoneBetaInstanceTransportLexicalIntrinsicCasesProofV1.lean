module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalPositiveBranchProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue unaryRecover binaryRecover)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue successorValue valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalCoverLambdaLexicalPositiveBranchProof (positiveBranchCases unitCheckedBranch)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1

attribute [local irreducible] programGraph

private theorem ownTypeReport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Ann : Program 1) (ctx raw ty : OTerm α)
    (own : D B Γ (programGraph (lexicalOwnType Ann) (suc ty) ![ctx,raw])) :
    D B Γ (unary Ann ty raw) := by
  apply programCases Ann ![raw] (unary Ann ty raw)
  intro β j Δ out keep ann
  rw [inputsRename] at ann
  have remains := renameInto own j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at remains
  let q := raw.relabel j
  let xs : Fin 2 → OTerm β := ![ctx.relabel j,q]
  have rawRead := projectionValue (body := B) (Gamma := Δ) 1 xs
  have known : D B Δ (programGraph (lexicalOwnType Ann) (suc out) xs) :=
    unaryValue .succ (atRawTerm Ann) (suc out) out xs (successorValue ![out])
      (unaryValue Ann (.projection 1) out q xs ann rawRead)
  have same := (valueUnique (lexicalOwnType Ann) (suc out) (suc (ty.relabel j)) xs known remains).map cancelSuc
  rw [unaryRename]
  exact outputTransport Ann out (ty.relabel j) ![q] same ann

set_option maxHeartbeats 560000 in
theorem exact_OpenLexicalIntrinsicCases : OpenLexicalIntrinsicCases := by
  intro B α Γ V Ann Adm Req ctx raw ty goal actual next
  have report : D B Γ (programGraph (lexicalIntrinsicBase V Ann Adm Req) (suc ty) ![ctx,raw]) := by
    have tape : (Fin.cons ctx (Fin.cons raw Fin.elim0) : Fin 2 → OTerm α) = ![ctx,raw] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t)) i
    change D B Γ (programGraph (lexicalIntrinsicBase V Ann Adm Req) (suc ty)
      (Fin.cons ctx (Fin.cons raw Fin.elim0))) at actual
    rwa [tape] at actual
  obtain ⟨admission,parsedOwn⟩ := unitCheckedBranch (admittedAtRaw V Adm) (parsedOwnType Ann Req)
    ctx raw ty report
  apply positiveBranchCases (atContext parser) (guardedOwnType Ann Req) ctx raw ty goal parsedOwn
  intro β j Δ parsed keep parserRun guarded
  apply positiveBranchCases (atRawTerm Req) (chosenOwnType Ann Req)
    (ctx.relabel j) (raw.relabel j) (ty.relabel j) (goal.relabel j) guarded
  intro γ k Θ need stay requirementRun chosen
  let n := k ∘ j
  have survives : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  let xs : Fin 2 → OTerm γ := ![ctx.relabel n,raw.relabel n]
  have parserActual := renameInto parserRun k Θ stay
  simp only [programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] at parserActual
  have admissionActual := renameInto admission n Θ survives
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at admissionActual
  simp only [Term.relabel_relabel] at requirementRun chosen
  have fields := conjunctionRecover (atRawTerm V) (atRawTerm Adm) xs admissionActual
  have rawRead := projectionValue (body := B) (Gamma := Θ) 1 xs
  have ctxRead := projectionValue (body := B) (Gamma := Θ) 0 xs
  have ⟨goodCtx,own⟩ := unitCheckedBranch (checkedAtContext Req) (lexicalOwnType Ann)
    (ctx.relabel n) (raw.relabel n) (ty.relabel n) chosen
  have contents : D B Θ (programGraph (requirementPayload Req) need xs) :=
    unaryValue predecessor (atRawTerm Req) need (suc need) xs (predecessorSuccessor need) requirementRun
  rw [formulaRelabelComposition]
  apply next γ n Θ (parsed.relabel k) need survives
  exact ⟨unaryRecover V (.projection 1) (suc z) (raw.relabel n) xs (andLeft fields) rawRead,
    unaryRecover Adm (.projection 1) (suc z) (raw.relabel n) xs (andRight fields) rawRead,
    ownTypeReport Ann (ctx.relabel n) (raw.relabel n) (ty.relabel n) own,
    unaryRecover Req (.projection 1) (suc need) (raw.relabel n) xs requirementRun rawRead,
    unaryRecover parser (.projection 0) (suc (parsed.relabel k)) (ctx.relabel n) xs parserActual ctxRead,
    binaryRecover requirementCheck (requirementPayload Req) (.projection 0)
      (suc z) need (ctx.relabel n) xs goodCtx contents ctxRead⟩

#print axioms exact_OpenLexicalIntrinsicCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
