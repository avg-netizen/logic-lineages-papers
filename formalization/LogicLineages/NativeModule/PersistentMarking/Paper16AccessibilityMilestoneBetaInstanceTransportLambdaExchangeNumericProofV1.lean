module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeEquationProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalWindowNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowExchangeAlgorithm (bits)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowInternalSparsePathEnvelope (field run nodeGood)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverLambdaLexicalWindowNumericProof (exact_LambdaLexicalFieldReads)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeEquationProofV1

private theorem atValue (P : Program 1) (i : Fin 2) (xs : List.Vector Nat 2) :
    evaluate (lambdaExchangeAt P i) xs = run P (xs.get i) := by
  change evaluate P (List.Vector.ofFn (fun _ : Fin 1 => xs.get i)) = _
  rw [vectorOne]
  rfl

private theorem headerBit (raw : Nat) : run (header 2 2) raw = 0 ∨ run (header 2 2) raw = 1 := by
  unfold run header nodeGood
  rw [actualConjunctionEvaluation]
  split <;> simp

set_option maxHeartbeats 400000 in
theorem exact_LambdaExchangeFrontCalibrated : LambdaExchangeFrontCalibrated := by
  intro s X V exchange syntaxFit left right
  rw [vectorTwo]
  let xs := left ::ᵥ right ::ᵥ nil
  change evaluate (lambdaExchangeFront X V) xs = (bits s.equivalentHeads left right).1.toNat
  rw [lambdaExchangeFront,evalBranch,atValue]
  change (if run (header 2 2) left = 0 then evaluate X xs else evaluate (lambdaExchangeActive X V) xs) = _
  rcases headerBit left with no | yes
  · rw [if_pos no]
    have fit := exchange left right
    rw [vectorTwo] at fit
    exact fit
  · rw [if_neg (by simpa only [yes] using Nat.one_ne_zero)]
    obtain ⟨fields,read,len⟩ := (exact_CoverHeaderUnpackNode 2 2 left).mp yes
    rcases fields with _ | ⟨dom,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    rcases headerBit right with noRight | yesRight
    · have malformed : ∀ fs, unpackNode right = some (2,fs) → fs.length ≠ 2 := by
        intro fs parsed length
        have impossible := (exact_CoverHeaderUnpackNode 2 2 right).mpr ⟨fs,parsed,length⟩
        rw [noRight] at impossible
        exact Nat.zero_ne_one impossible
      have empty := exact_LiteralLambdaExchangeReject s.equivalentHeads dom child right malformed
      rw [← codeOfNode read] at empty
      rw [lambdaExchangeActive,actualConjunctionEvaluation,atValue]
      change (if run (header 2 2) right = 1 ∧ _ then 1 else 0) = _
      simp [noRight,empty]
    · obtain ⟨fields,readRight,len⟩ := (exact_CoverHeaderUnpackNode 2 2 right).mp yesRight
      rcases fields with _ | ⟨dom',_ | ⟨child',_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
      obtain ⟨ld,lc⟩ := exact_LambdaLexicalFieldReads read
      obtain ⟨rd,rc⟩ := exact_LambdaLexicalFieldReads readRight
      have domainBit : evaluate lambdaExchangeBinders xs = if dom = dom' then 1 else 0 := by
        rw [lambdaExchangeBinders,evaluate,vectorTwo]
        change evaluate InternalEqualityTest.equalityTest
          (evaluate (lambdaExchangeAt (field 0) 0) xs ::ᵥ
            evaluate (lambdaExchangeAt (field 0) 1) xs ::ᵥ nil) = _
        rw [atValue,atValue]
        change evaluate InternalEqualityTest.equalityTest
          (run (field 0) left ::ᵥ run (field 0) right ::ᵥ nil) = _
        rw [ld,rd,exactEqualityEvaluation]
      have childBit : evaluate (lambdaExchangeBodies X) xs = (bits s.equivalentHeads child child').1.toNat := by
        rw [lambdaExchangeBodies,evaluate,vectorTwo]
        change evaluate X (evaluate (lambdaExchangeAt (field 1) 0) xs ::ᵥ
          evaluate (lambdaExchangeAt (field 1) 1) xs ::ᵥ nil) = _
        rw [atValue,atValue]
        change evaluate X (run (field 1) left ::ᵥ run (field 1) right ::ᵥ nil) = _
        have value := exchange child child'
        rw [vectorTwo] at value
        rw [lc,rc]
        exact value
      have L : evaluate (lambdaExchangeAt V 0) xs = (syntaxBits left).1.toNat := by
        rw [atValue]
        exact syntaxFit left
      have R : evaluate (lambdaExchangeAt V 1) xs = (syntaxBits right).1.toNat := by
        rw [atValue]
        exact syntaxFit right
      have headRight : evaluate (lambdaExchangeAt (header 2 2) 1) xs = 1 := by
        rw [atValue]
        exact yesRight
      have law := exact_LiteralLambdaExchangeEquation s.equivalentHeads dom child dom' child'
      change (bits s.equivalentHeads (packNode 2 [dom,child]) (packNode 2 [dom',child'])).1 = _ at law
      rw [← codeOfNode read,← codeOfNode readRight] at law
      rw [lambdaExchangeActive,actualConjunctionEvaluation,actualConjunctionEvaluation,
        actualConjunctionEvaluation,actualConjunctionEvaluation,headRight,L,R,childBit,domainBit,law]
      by_cases same : dom = dom'
      · have equal : (dom == dom') = true := beq_iff_eq.mpr same
        simp only [if_pos same,equal]
        cases (syntaxBits left).1 <;> cases (syntaxBits right).1 <;>
          cases (bits s.equivalentHeads child child').1 <;> simp
      · have different : (dom == dom') = false := Bool.eq_false_iff.mpr (fun h => same (eq_of_beq h))
        simp [same,different]

#print axioms exact_LambdaExchangeFrontCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeNumericProofV1
