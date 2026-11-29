module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawGuardProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Numeric proofs of the frozen `LowSourceRootParts`, `BottomPartTarget`, `BoundNoContext`,
`HeadFrontLeafFit`, `HeadOtherFallback`
(`Paper16AccessibilityMilestoneSourceFrontTargetsV2`; Fable D2, 28 November 2026). Templates:
`NumberedWindowAtomicRawStepRootProof.atomicParts`,
`NumberedWindowInternalLiteralAuxRootLeafFitProof.exact_AuxiliaryLeafFit`,
`NumberedWindowInternalLiteralLambdaFrameNumericProof.exact_LiteralLambdaFallback`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontNumericProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorTwo exactEqualityEvaluation)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open NumberedWindowFieldAlgorithm (unpackNode pack packNode)
open NumberedWindowAtomicRawStep (bottomRaw)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowRawContextAlgorithm (next context)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw encodeFrame)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open NumberedWindowInternalSparseRawTickTargets (ActualFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralAtomicRawGuardProof (bottomCode)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2

private theorem headerFromView {q tag : Nat} {fs : List Nat}
    (view : unpackNode q = some (tag,fs)) : run cellHead q = tag := by
  rw [codeOfNode view]
  exact (headTailOfCell (cellAt tag (pack fs))).1

private theorem headValue (k q w r : Nat) :
    evaluate (headTest k) (tape q w r) = (if run cellHead q = k then 1 else 0) := by
  rw [headTest,atSlot]
  unfold run
  change evaluate equalityTest (List.Vector.ofFn fun i : Fin 2 =>
    evaluate ((![cellHead,literal 1 k] : Fin 2 → Program 1) i) (q ::ᵥ nil)) = _
  rw [vectorTwo]
  change evaluate equalityTest
    (evaluate cellHead (q ::ᵥ nil) ::ᵥ evaluate (literal 1 k) (q ::ᵥ nil) ::ᵥ nil) = _
  rw [literalEvaluation,exactEqualityEvaluation]

private theorem anyFalse {β : Type} (o : Option β) (f : β → Bool)
    (h : ∀ p, o = some p → f p = false) : o.any f = false := by
  cases o with
  | none => rfl
  | some p => exact h p rfl

private theorem notHead {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2)
    (p : Nat × List Nat) (view : unpackNode q = some p) : p.1 ≠ 4 ∧ p.1 ≠ 5 := by
  obtain ⟨t,fs⟩ := p
  have e : run cellHead q = t := headerFromView view
  change t ≠ 4 ∧ t ≠ 5
  rcases low with l | l <;> constructor <;> omega

private theorem guardedFalse (q r : Nat) :
    NumberedWindowMarkRootAlgorithm.guarded q r false = false := by
  simp [NumberedWindowMarkRootAlgorithm.guarded]

private theorem markFalse {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2) (k r : Nat) :
    NumberedWindowMarkRootAlgorithm.mark k q r = false := by
  have inner : (unpackNode q).any (NumberedWindowMarkRootAlgorithm.markBody k r) = false := by
    apply anyFalse
    intro p view
    have h := (notHead low p view).1
    simp [NumberedWindowMarkRootAlgorithm.markBody,h]
  change NumberedWindowMarkRootAlgorithm.guarded q r
    ((unpackNode q).any (NumberedWindowMarkRootAlgorithm.markBody k r)) = false
  rw [inner]
  exact guardedFalse q r

private theorem lowerFalse {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2) (r : Nat) :
    NumberedWindowMarkRootAlgorithm.lower q r = false := by
  have inner : (unpackNode q).any (NumberedWindowMarkRootAlgorithm.lowerBody r) = false := by
    apply anyFalse
    intro p view
    have h := (notHead low p view).2
    simp [NumberedWindowMarkRootAlgorithm.lowerBody,h]
  change NumberedWindowMarkRootAlgorithm.guarded q r
    ((unpackNode q).any (NumberedWindowMarkRootAlgorithm.lowerBody r)) = false
  rw [inner]
  exact guardedFalse q r

private theorem selectFalse {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2)
    (extra : Bool) (i : Nat) (ds : List Nat) (r : Nat) :
    NumberedWindowSelectAlgorithm.select extra i ds q r = false := by
  have inner : (unpackNode q).any (NumberedWindowSelectAlgorithm.body extra i ds r) = false := by
    apply anyFalse
    intro p view
    have h := (notHead low p view).2
    simp [NumberedWindowSelectAlgorithm.body,h]
  change NumberedWindowMarkRootAlgorithm.guarded q r
    ((unpackNode q).any (NumberedWindowSelectAlgorithm.body extra i ds r)) = false
  rw [inner]
  exact guardedFalse q r

private theorem copyFalse {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2)
    (xs : Entries) (heads : List Nat) (r : Nat) :
    NumberedWindowCopyAlgorithm.copy xs heads q r = false := by
  have inner : (unpackNode q).any (fun p => (unpackNode r).any
      (NumberedWindowCopyAlgorithm.copyRows xs heads p)) = false := by
    apply anyFalse
    intro p view
    have h := (notHead low p view).2
    apply anyFalse
    intro t _
    simp [NumberedWindowCopyAlgorithm.copyRows,h]
  change NumberedWindowMarkRootAlgorithm.guarded q r ((unpackNode q).any (fun p =>
    (unpackNode r).any (NumberedWindowCopyAlgorithm.copyRows xs heads p))) = false
  rw [inner]
  exact guardedFalse q r

private theorem statFalse {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2)
    (xs : Entries) (heads : List Nat) (part r : Nat) :
    NumberedWindowStatRootAlgorithm.stat xs heads part q r = false := by
  have inner : (unpackNode q).any (fun p => (unpackNode r).any
      (NumberedWindowStatRootAlgorithm.rows xs heads part p)) = false := by
    apply anyFalse
    intro p view
    have h := (notHead low p view).2
    apply anyFalse
    intro t _
    simp [NumberedWindowStatRootAlgorithm.rows,h]
  change NumberedWindowMarkRootAlgorithm.guarded q r ((unpackNode q).any (fun p =>
    (unpackNode r).any (NumberedWindowStatRootAlgorithm.rows xs heads part p))) = false
  rw [inner]
  exact guardedFalse q r

private theorem fabsFalse {q : Nat} (low : run cellHead q = 1 ∨ run cellHead q = 2) (r : Nat) :
    NumberedWindowBinderRootAlgorithm.fabs q r = false := by
  have inner : (unpackNode q).any (NumberedWindowBinderRootAlgorithm.fabsRow r) = false := by
    apply anyFalse
    intro p view
    have h := (notHead low p view).2
    simp [NumberedWindowBinderRootAlgorithm.fabsRow,h]
  change NumberedWindowMarkRootAlgorithm.guarded q r
    ((unpackNode q).any (NumberedWindowBinderRootAlgorithm.fabsRow r)) = false
  rw [inner]
  exact guardedFalse q r

theorem exact_LowSourceRootParts : LowSourceRootParts := by
  intro entries heads q r tag fs low small
  have hmark := markFalse low
  have hlower := lowerFalse low
  have hselect := selectFalse low
  have hcopy := copyFalse low entries heads
  have hstat := statFalse low entries heads
  have hfabs := fabsFalse low
  rcases tag with _ | _ | _ | _ | _ | _ | tag <;>
    rcases fs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;>
    first
      | omega
      | simp [parts,fixed,hmark,hlower,hselect,hcopy,hstat,hfabs]

theorem exact_BottomPartTarget : BottomPartTarget := by
  intro entries heads q r fs yes
  cases fs with
  | cons _ _ => cases yes
  | nil =>
    change NumberedWindowMarkRootAlgorithm.bottom q r = true at yes
    unfold NumberedWindowMarkRootAlgorithm.bottom NumberedWindowMarkRootAlgorithm.guarded at yes
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at yes
    exact ⟨_,yes.2.2.2.symm⟩

theorem exact_BoundNoContext : BoundNoContext := by
  intro q w r head
  cases wr : unpackNode w with
  | none => simp [fallbackValue,wr]
  | some p =>
    rcases p with ⟨tag,fs⟩
    cases qr : unpackNode q with
    | none => simp [fallbackValue,next,wr,qr]
    | some p =>
      rcases p with ⟨t,args⟩
      have e := (headerFromView qr).symm.trans head
      subst t
      simp only [fallbackValue,next,wr,qr,Option.bind_eq_bind,Option.bind_some]
      cases rr : unpackNode r with
      | none => rfl
      | some dst =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        rcases dst with ⟨dt,ds⟩
        unfold context
        split <;> first | rfl | simp_all

private theorem addCheck (p g : Program 3) (v : List.Vector Nat 3) (b : Bool)
    (old : evaluate p v = b.toNat) (ok : b = true → evaluate g v = 1) :
    evaluate (conjunction p g) v = b.toNat := by
  rw [conjunctionEvaluation,old]
  cases b with
  | false => rfl
  | true => simp [ok rfl]

theorem exact_HeadFrontLeafFit : HeadFrontLeafFit := by
  intro entries heads leaf old tag q cert r fs parsed
  change evaluate (headFrontLeaf leaf tag) (tape q cert r) = _
  have actual := old tag q cert r fs parsed
  simp only [headFrontLeaf]
  split
  · rename_i low
    rw [evalBranch,headValue]
    by_cases one : run cellHead q = 1
    · rw [if_pos one,if_neg (by decide : (1 : Nat) ≠ 0),
        exact_LowSourceRootParts entries heads q r tag fs (Or.inl one) low]
      rfl
    · rw [if_neg one,if_pos rfl,evalBranch,headValue]
      by_cases two : run cellHead q = 2
      · rw [if_pos two,if_neg (by decide : (1 : Nat) ≠ 0),
          exact_LowSourceRootParts entries heads q r tag fs (Or.inr two) low]
        rfl
      · rw [if_neg two,if_pos rfl]
        exact actual
  · split
    · rename_i eq
      subst eq
      apply addCheck (leaf 7) targetBottomShape (tape q cert r) _ actual
      intro yes
      obtain ⟨t,rfl⟩ := exact_BottomPartTarget entries heads q r fs yes
      rw [targetBottomShape,atSlot]
      exact (bottomCode (bottomRaw t)).mpr ⟨t,rfl⟩
    · exact actual

theorem exact_HeadOtherFallback : HeadOtherFallback := by
  intro other old q w r
  change evaluate (headOther other) (tape q w r) = _
  rw [headOther,evalBranch,headValue]
  by_cases one : run cellHead q = 1
  · rw [if_pos one,if_neg (by decide : (1 : Nat) ≠ 0),exact_BoundNoContext q w r one]
    rfl
  · rw [if_neg one,if_pos rfl]
    exact old q w r

#print axioms exact_LowSourceRootParts
#print axioms exact_BottomPartTarget
#print axioms exact_BoundNoContext
#print axioms exact_HeadFrontLeafFit
#print axioms exact_HeadOtherFallback

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontNumericProofV2
