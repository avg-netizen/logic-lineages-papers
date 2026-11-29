module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue outputTransport valueUnique)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1 (requirementAppend)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendScopeProofV1 (exact_LexicalAppendAtUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendProofV1 (exact_OpenLexicalAppend)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (after needPredecessor joinRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem introduce (left right joined : OTerm α)
    (original : D B Γ (requirementAppend left right joined)) :
    D B Γ (lexicalJoinReport left right joined) := by
  let xs : Fin 2 → OTerm α := Fin.cons (suc left) (Fin.cons (suc right) Fin.elim0)
  let first : Program 2 := needPredecessor (.projection 0)
  let last : Program 2 := needPredecessor (.projection 1)
  let contents : Program 2 := .composition append ![first,last]
  let present := after .succ contents
  let liveRight := branch (.projection 1) (constantZero 2) present
  have onLeft : D B Γ (programGraph first left xs) :=
    unaryValue predecessor (.projection 0) left (suc left) xs (predecessorSuccessor left) (projectionValue 0 xs)
  have onRight : D B Γ (programGraph last right xs) :=
    unaryValue predecessor (.projection 1) right (suc right) xs (predecessorSuccessor right) (projectionValue 1 xs)
  have mapped : D B Γ (programGraph contents joined xs) :=
    binaryValue append first last joined left right xs original onLeft onRight
  have valued : D B Γ (programGraph present (suc joined) xs) :=
    unaryValue .succ contents (suc joined) joined xs (successorValue ![joined]) mapped
  have output : D B Γ (programGraph liveRight (suc joined) xs) :=
    successorBranchIntro (.projection 1) (constantZero 2) present (suc joined) right xs
      (projectionValue 1 xs) valued
  exact successorBranchIntro (.projection 0) (constantZero 2) liveRight (suc joined) left xs
    (projectionValue 0 xs) output

theorem exact_OpenLexicalJoinReport : OpenLexicalJoinReport := by
  intro B α Γ left right joined
  constructor
  · intro observed
    apply programCases append ![left,right] (requirementAppend left right joined)
    intro β j Δ computed keep appendRun
    rw [binaryInputsRename] at appendRun
    let l := left.relabel j
    let r := right.relabel j
    let q := joined.relabel j
    let pair : Fin 2 → OTerm β := Fin.cons l (Fin.cons r Fin.elim0)
    have eqTape : pair = ![l,r] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
    have original : D B Δ (requirementAppend l r computed) := by
      change D B Δ (programGraph append computed pair)
      rw [eqTape]
      exact appendRun
    have known := introduce l r computed original
    have seen := renameInto observed j Δ keep
    simp only [lexicalJoinReport,graph2Rename,sucRelabel] at known seen
    have eq := (valueUnique joinRequirements (suc computed) (suc q)
      (Fin.cons (suc l) (Fin.cons (suc r) Fin.elim0)) known seen).map cancelSuc
    simp only [requirementAppend,graph2Rename]
    exact outputTransport append computed q pair eq original
  · exact introduce left right joined

theorem exact_OpenLexicalJoinHolds : OpenLexicalJoinHolds := by
  intro B α Γ left right joined ctx observed
  have known := (exact_OpenLexicalJoinReport B α Γ left right joined).mp observed
  have result := exact_LexicalAppendAtUse left ![right,joined,ctx] (exact_OpenLexicalAppend B α Γ left)
  obtain ⟨accepting⟩ := known
  obtain ⟨declared⟩ := result
  have law := Derivation.implicationElimination declared accepting
  exact ⟨fun proof => proof.map (fun d => Derivation.implicationElimination (Derivation.conjunctionRight law) d),
    fun proof => proof.map (fun d => Derivation.implicationElimination (Derivation.conjunctionLeft law) d)⟩

#print axioms exact_OpenLexicalJoinReport
#print axioms exact_OpenLexicalJoinHolds

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1
