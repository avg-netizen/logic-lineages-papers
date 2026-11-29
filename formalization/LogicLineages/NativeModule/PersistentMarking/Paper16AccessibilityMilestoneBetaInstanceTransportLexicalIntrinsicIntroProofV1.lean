module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementCheck requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalIntrinsicIntro : OpenLexicalIntrinsicIntro := by
  intro B α Γ V Ann Adm Req ctx raw ty parsed need reports
  obtain ⟨valid,admittedRaw,anno,requirements,parse,typed⟩ := reports
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  have ctxRead := projectionValue (body := B) (Gamma := Γ) 0 xs
  have rawRead := projectionValue (body := B) (Gamma := Γ) 1 xs
  have needRead : D B Γ (programGraph (atRawTerm Req) (suc need) xs) :=
    unaryValue Req (.projection 1) (suc need) raw xs requirements rawRead
  have needData : D B Γ (programGraph (requirementPayload Req) need xs) :=
    unaryValue predecessor (atRawTerm Req) need (suc need) xs (predecessorSuccessor need) needRead
  have rawCheck : D B Γ (programGraph (admittedAtRaw V Adm) (suc z) xs) :=
    conjunctionAccept (atRawTerm V) (atRawTerm Adm) xs
      (unaryValue V (.projection 1) (suc z) raw xs valid rawRead)
      (unaryValue Adm (.projection 1) (suc z) raw xs admittedRaw rawRead)
  have slotCheck : D B Γ (programGraph (checkedAtContext Req) (suc z) xs) :=
    binaryValue requirementCheck (requirementPayload Req) (.projection 0)
      (suc z) need ctx xs typed needData ctxRead
  have parserRead : D B Γ (programGraph (atContext parser) (suc parsed) xs) :=
    unaryValue parser (.projection 0) (suc parsed) ctx xs parse ctxRead
  have ownType : D B Γ (programGraph (lexicalOwnType Ann) (suc ty) xs) :=
    unaryValue .succ (atRawTerm Ann) (suc ty) ty xs (successorValue ![ty])
      (unaryValue Ann (.projection 1) ty raw xs anno rawRead)
  have chosen : D B Γ (programGraph (chosenOwnType Ann Req) (suc ty) xs) :=
    successorBranchIntro (normalize (checkedAtContext Req)) (constantZero 2) (lexicalOwnType Ann)
      (suc ty) z xs (normalizeAccept (checkedAtContext Req) xs slotCheck) ownType
  have guarded : D B Γ (programGraph (guardedOwnType Ann Req) (suc ty) xs) :=
    successorBranchIntro (atRawTerm Req) (constantZero 2) (chosenOwnType Ann Req)
      (suc ty) need xs needRead chosen
  have parsedType : D B Γ (programGraph (parsedOwnType Ann Req) (suc ty) xs) :=
    successorBranchIntro (atContext parser) (constantZero 2) (guardedOwnType Ann Req)
      (suc ty) parsed xs parserRead guarded
  have tape : (Fin.cons ctx (Fin.cons raw Fin.elim0) : Fin 2 → OTerm α) = xs := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  change D B Γ (programGraph (lexicalIntrinsicBase V Ann Adm Req) (suc ty)
    (Fin.cons ctx (Fin.cons raw Fin.elim0)))
  rw [tape]
  exact successorBranchIntro (normalize (admittedAtRaw V Adm)) (constantZero 2) (parsedOwnType Ann Req)
    (suc ty) z xs (normalizeAccept (admittedAtRaw V Adm) xs rawCheck) parsedType

#print axioms exact_OpenLexicalIntrinsicIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
