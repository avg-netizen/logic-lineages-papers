module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayReportProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (projectionValue valueUnique)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue binaryRecover)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1

attribute [local irreducible] programGraph

private theorem readDischarge {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (raw binder ctx out : OTerm α) (known : D B Γ (discharged raw binder out)) :
    D B Γ (programGraph lexicalDischargeAt out ![raw,binder,ctx]) :=
  binaryValue requirementDischarge (.projection 0) (.projection 1) out raw binder ![raw,binder,ctx]
    known (projectionValue 0 ![raw,binder,ctx]) (projectionValue 1 ![raw,binder,ctx])

theorem exact_OpenDischargedHolds : OpenDischargedHolds := by
  intro B α Γ raw binder ctx result known
  let xs : Fin 3 → OTerm α := ![raw,binder,ctx]
  have chosen := readDischarge raw binder ctx (suc result) known
  have contents := unaryValue predecessor lexicalDischargeAt result (suc result) xs
    (predecessorSuccessor result) chosen
  have ctxRead := projectionValue (body := B) (Gamma := Γ) 2 xs
  constructor
  · intro yes
    have accepts := successorBranchElim lexicalDischargeAt (constantZero 3) lexicalResultCheck
      (suc z) result xs chosen yes
    exact binaryRecover requirementCheck lexicalResult (.projection 2) (suc z) result ctx
      xs accepts contents ctxRead
  · intro hold
    have accepts := binaryValue requirementCheck lexicalResult (.projection 2) (suc z) result ctx
      xs hold contents ctxRead
    exact successorBranchIntro lexicalDischargeAt (constantZero 3) lexicalResultCheck
      (suc z) result xs chosen accepts

theorem exact_OpenDischargedRejects : OpenDischargedRejects := by
  intro B α Γ raw binder ctx missing seen
  let xs : Fin 3 → OTerm α := ![raw,binder,ctx]
  have rejected := readDischarge raw binder ctx z missing
  have impossible := zeroBranchElim lexicalDischargeAt (constantZero 3) lexicalResultCheck
    (suc z) xs rejected seen
  obtain ⟨same⟩ := valueUnique (constantZero 3) (suc z) z xs impossible (constantZeroValue xs)
  exact ⟨sucNeZeroApply same⟩

#print axioms exact_OpenDischargedHolds
#print axioms exact_OpenDischargedRejects

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayReportProofV1
