module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementTermRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementArgsRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementFitProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalApplicationCertificateConstructors (pairOf)
open InternalPairingEvaluationProof (exactPairingEvaluation)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero rowSucc)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (AnnotationFit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementTermRowsProofV1 (exact_LexicalTermRequirementsAtRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementArgsRowsProofV1 (exact_LexicalArgsRequirementsAtRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
  (exact_LexicalComposeTwo exact_LexicalComposeThree)

private theorem rowFit (F Ann AnnArgs DeclArgs : Program 1)
    (fFit : OffLayoutRequirementFit F) (aFit : AnnotationFit Ann)
    (asFit : ArgumentAnnotationFit AnnArgs) (dFit : DeclarationArgumentFit DeclArgs)
    (ps : List.Vector Nat 2) (raw : Nat) :
    evaluate (scratchRow requirementBase (requirementTableStep F Ann AnnArgs DeclArgs)) (raw ::ᵥ ps) =
      encodeRequirementRow raw := by
  induction raw using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero =>
      rw [rowZero,requirementBase,pairOf,exact_LexicalComposeTwo]
      change evaluate InternalPairing.pairing (0 ::ᵥ 1 ::ᵥ nil) = Nat.pair 0 1
      exact exactPairingEvaluation 0 1
    | succ i =>
      let R := requirementTableStep F Ann AnnArgs DeclArgs
      have earlier (raw : Nat) (bound : raw ≤ i) := ih raw (Nat.lt_succ_of_le bound)
      have terms := exact_LexicalTermRequirementsAtRank F Ann AnnArgs DeclArgs fFit aFit asFit dFit i ps earlier
      have args := exact_LexicalArgsRequirementsAtRank R i ps earlier
      have stage (xs : List.Vector Nat 4) :
          evaluate R xs = Nat.pair (evaluate (requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)) xs)
            (evaluate requirementArgsRow xs) := by
        change evaluate (pairOf (requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)) requirementArgsRow)
          xs = _
        rw [pairOf,exact_LexicalComposeTwo,exactPairingEvaluation]
      rw [rowSucc,stage,terms,args]
      rfl

theorem exact_RecursiveLexicalRequirementFit : RawRequirementTableFit := by
  intro F Ann AnnArgs DeclArgs fFit aFit asFit dFit
  have row (q : Nat) : evaluate (requirementTableRow F Ann AnnArgs DeclArgs) (q ::ᵥ nil) =
      encodeRequirementRow q := by
    rw [requirementTableRow,exact_LexicalComposeThree]
    exact rowFit F Ann AnnArgs DeclArgs fFit aFit asFit dFit _ q
  constructor
  · intro q
    exact (exact_LexicalRequirementProjections _ (q ::ᵥ nil) q (row q)).1
  · intro q
    exact (exact_LexicalRequirementProjections _ (q ::ᵥ nil) q (row q)).2

#print axioms exact_RecursiveLexicalRequirementFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementFitProofV1
