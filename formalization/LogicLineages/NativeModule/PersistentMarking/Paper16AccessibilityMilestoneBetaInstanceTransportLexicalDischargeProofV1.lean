module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof
  (pairLeft pairRight unaryValue binaryValue)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem physicalParts (entry prev binder i ty : OTerm α)
    (source : D B Γ (requirementEntry entry i ty)) :
    D B Γ (programGraph dischargeIndex i ![entry,prev,binder]) ∧
      D B Γ (programGraph dischargeType ty ![entry,prev,binder]) := by
  let xs : Fin 3 → OTerm α := ![entry,prev,binder]
  let P : Program 3 := .projection 0
  exact ⟨unaryValue ID1Completion.InternalUnpair.left P i entry xs
      (pairLeft entry i ty source) (projectionValue 0 xs),
    unaryValue ID1Completion.InternalUnpair.right P ty entry xs
      (pairRight entry i ty source) (projectionValue 0 xs)⟩

private theorem active (entry old binder value : OTerm α)
    (known : D B Γ (programGraph (branch dischargeIndex dischargeDrop dischargeKeep)
      value ![entry,suc old,binder])) :
    D B Γ (programGraph dischargeStep value ![entry,suc old,binder]) :=
  successorBranchIntro (.projection 1) (constantZero 3) (branch dischargeIndex dischargeDrop dischargeKeep)
    value old ![entry,suc old,binder] (projectionValue 1 ![entry,suc old,binder]) known

theorem exact_LexicalDischargeNil : LexicalDischargeNil := by
  intro B α Γ binder
  exact nilValue (constantOne 1) dischargeStep (suc z) (Fin.cons binder Fin.elim0)
    (oneConstantValue (Fin.cons binder Fin.elim0))

theorem exact_LexicalDischargeZeroTail : LexicalDischargeZeroTail := by
  intro B α Γ raw entry tail binder cell failure
  let tape : Fin 3 → OTerm α := ![entry,z,binder]
  have stopped : D B Γ (programGraph dischargeStep z tape) :=
    zeroBranchIntro (.projection 1) (constantZero 3) (branch dischargeIndex dischargeDrop dischargeKeep)
      z tape (projectionValue 1 tape) (constantZeroValue tape)
  exact consValue (constantOne 1) dischargeStep raw entry tail z z
    (Fin.cons binder Fin.elim0) cell failure stopped

theorem exact_LexicalDischargeNewest : LexicalDischargeNewest := by
  intro B α Γ raw entry tail binder ty out cell pair old
  let tape : Fin 3 → OTerm α := ![entry,suc out,binder]
  have parts := physicalParts entry (suc out) binder z ty pair
  have write (res : OTerm α) (chosen : D B Γ (programGraph dischargeDrop res tape)) :
      D B Γ (discharged raw binder res) := by
    have ready := zeroBranchIntro dischargeIndex dischargeDrop dischargeKeep res tape parts.1 chosen
    exact consValue (constantOne 1) dischargeStep raw entry tail (suc out) res
      (Fin.cons binder Fin.elim0) cell old (active entry out binder res ready)
  constructor
  · intro same
    have yes := binaryValue equalityTest dischargeType (.projection 2) (suc z) ty binder tape
      (equalityOfEqual ty binder same) parts.2 (projectionValue 2 tape)
    exact write (suc out) (successorBranchIntro dischargeSame (constantZero 3) (.projection 1)
      (suc out) z tape yes (projectionValue 1 tape))
  · intro unequal
    have no := binaryValue equalityTest dischargeType (.projection 2) z ty binder tape
      (equalityReject ty binder unequal) parts.2 (projectionValue 2 tape)
    exact write z (zeroBranchIntro dischargeSame (constantZero 3) (.projection 1)
      z tape no (constantZeroValue tape))

theorem exact_LexicalDischargeOlder : LexicalDischargeOlder := by
  intro B α Γ raw entry tail binder idx ty out entry' result cell pair old pair' cell'
  let tape : Fin 3 → OTerm α := ![entry,suc out,binder]
  have parts := physicalParts entry (suc out) binder (suc idx) ty pair
  have down := unaryValue predecessor dischargeIndex idx (suc idx) tape (predecessorSuccessor idx) parts.1
  have rest : D B Γ (programGraph dischargeTail out tape) :=
    unaryValue predecessor (.projection 1) out (suc out) tape (predecessorSuccessor out)
      (projectionValue 1 tape)
  have packed := binaryValue pairing dischargePred dischargeType entry' idx ty tape pair' down parts.2
  let write : Program 3 := .composition consCode ![dischargeEntry,dischargeTail]
  have seed : D B Γ (programGraph write result tape) :=
    binaryValue consCode dischargeEntry dischargeTail result entry' out tape cell' packed rest
  have finish : D B Γ (programGraph dischargeKeep (suc result) tape) :=
    unaryValue .succ write (suc result) result tape (successorValue ![result]) seed
  have chosen := successorBranchIntro dischargeIndex dischargeDrop dischargeKeep (suc result) idx
    tape parts.1 finish
  exact consValue (constantOne 1) dischargeStep raw entry tail (suc out) (suc result)
    (Fin.cons binder Fin.elim0) cell old (active entry out binder (suc result) chosen)

#print axioms exact_LexicalDischargeNil
#print axioms exact_LexicalDischargeZeroTail
#print axioms exact_LexicalDischargeNewest
#print axioms exact_LexicalDischargeOlder

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeProofV1
