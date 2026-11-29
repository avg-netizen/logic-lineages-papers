module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof

/-! Frozen target SHA-256 b14844156f2f93824fdd0ac269269785311b795cffe0a150b71458a325f23bae. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open InternalAcceptance (conjunction constantZero)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open InternalLessThan (ltTest)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode nodePacked)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity applyValue)
open NumberedWindowStatAlgorithm (markHere atomic)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2

private theorem bothOne {n : Nat} (p q : Program n) (v : List.Vector Nat n) :
    evaluate (conjunction p q) v = 1 ↔ evaluate p v = 1 ∧ evaluate q v = 1 := by
  rw [conjunctionEvaluation]
  split <;> simp_all

private theorem binaryEval (p q r : Program 2) (v : List.Vector Nat 2) :
    evaluate (.composition p ![q,r]) v = evaluate p (evaluate q v ::ᵥ evaluate r v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem endpoint (p : Program 1) (i : Fin 2) (v : List.Vector Nat 2) :
    evaluate (atEndpoint p i) v = run p (v.get i) := by
  rw [atEndpoint,evaluate,vectorOne] <;> rfl

private theorem headerOne (tag n u : Nat) :
    run (header tag n) u = 1 ↔ ∃ fields, unpackNode u = some (tag,fields) ∧ fields.length = n :=
  nodeArity (literal 1 tag) n u tag (literalEvaluation 1 tag (u ::ᵥ nil))

private theorem fieldEval (a b : Nat) (as bs : List Nat) (i j : Nat) :
    evaluate (statEndpointEqual i j) (packNode a as ::ᵥ packNode b bs ::ᵥ nil) = 1 ↔
      (as.drop i).headD 0 = (bs.drop j).headD 0 := by
  rw [statEndpointEqual,binaryEval,endpoint,endpoint]
  change evaluate equalityTest
    (run (field i) (packNode a as) ::ᵥ run (field j) (packNode b bs) ::ᵥ nil) = 1 ↔ _
  rw [fieldPacked,fieldPacked,exactEqualityEvaluation]
  split <;> simp_all

private theorem ordAt (Decl : Program 1) (fit : DeclarationTypeFit Decl)
    (f bs g ty label target extra : Nat) :
    evaluate (statAtomicOrdinary Decl) (packNode 4 [f,bs] ::ᵥ packNode 5 [g,ty,label,target,extra] ::ᵥ nil) = 1 ↔
      f = g ∧ (declaration f).1 = ty ∧ bs = target ∧ extra = 0 := by
  let q := packNode 4 [f,bs]
  let r := packNode 5 [g,ty,label,target,extra]
  let xs := q ::ᵥ r ::ᵥ nil
  have qHeader : evaluate (atEndpoint (header 4 2) 0) xs = 1 := by
    rw [endpoint]
    exact (headerOne 4 2 q).2 ⟨[f,bs],nodePacked 4 _,rfl⟩
  have rHeader : evaluate (atEndpoint (header 5 5) 1) xs = 1 := by
    rw [endpoint]
    exact (headerOne 5 5 r).2 ⟨[g,ty,label,target,extra],nodePacked 5 _,rfl⟩
  have head : evaluate (statEndpointEqual 0 0) xs = 1 ↔ f = g :=
    fieldEval 4 5 [f,bs] [g,ty,label,target,extra] 0 0
  have base : evaluate (statEndpointEqual 1 3) xs = 1 ↔ bs = target :=
    fieldEval 4 5 [f,bs] [g,ty,label,target,extra] 1 3
  have written : evaluate (.composition equalityTest
      ![atEndpoint (applyUnary Decl (field 0)) 0,atEndpoint (field 1) 1]) xs = 1 ↔
      (declaration f).1 = ty := by
    rw [binaryEval,endpoint,endpoint]
    change evaluate equalityTest
      (run (applyUnary Decl (field 0)) q ::ᵥ run (field 1) r ::ᵥ nil) = 1 ↔ _
    rw [applyValue]
    simp only [q,r,fieldPacked]
    change evaluate equalityTest (evaluate Decl (f ::ᵥ nil) ::ᵥ ty ::ᵥ nil) = 1 ↔ _
    rw [fit,exactEqualityEvaluation]
    split <;> simp_all
  have empty : evaluate (.composition equalityTest ![atEndpoint (field 4) 1,constantZero 2]) xs = 1 ↔
      extra = 0 := by
    rw [binaryEval,endpoint]
    change evaluate equalityTest (run (field 4) r ::ᵥ 0 ::ᵥ nil) = 1 ↔ _
    simp only [r,fieldPacked]
    change evaluate equalityTest (extra ::ᵥ 0 ::ᵥ nil) = 1 ↔ _
    rw [exactEqualityEvaluation]
    split <;> simp_all
  change evaluate (statAtomicOrdinary Decl) xs = 1 ↔ _
  simp only [statAtomicOrdinary,bothOne,qHeader,rHeader,true_and,head,base,written,empty]

private theorem numAt (f ty high bs es g written low target extra : Nat) :
    evaluate statAtomicNumbered
      (packNode 5 [f,ty,high,bs,es] ::ᵥ packNode 5 [g,written,low,target,extra] ::ᵥ nil) = 1 ↔
      f = g ∧ ty = written ∧ low < high ∧ bs = target ∧ es = extra := by
  let fs := [f,ty,high,bs,es]
  let rs := [g,written,low,target,extra]
  let q := packNode 5 fs
  let r := packNode 5 rs
  let xs := q ::ᵥ r ::ᵥ nil
  have qHeader : evaluate (atEndpoint (header 5 5) 0) xs = 1 := by
    rw [endpoint]
    exact (headerOne 5 5 q).2 ⟨fs,nodePacked 5 _,rfl⟩
  have rHeader : evaluate (atEndpoint (header 5 5) 1) xs = 1 := by
    rw [endpoint]
    exact (headerOne 5 5 r).2 ⟨rs,nodePacked 5 _,rfl⟩
  have head : evaluate (statEndpointEqual 0 0) xs = 1 ↔ f = g := fieldEval 5 5 fs rs 0 0
  have annotation : evaluate (statEndpointEqual 1 1) xs = 1 ↔ ty = written := fieldEval 5 5 fs rs 1 1
  have base : evaluate (statEndpointEqual 3 3) xs = 1 ↔ bs = target := fieldEval 5 5 fs rs 3 3
  have more : evaluate (statEndpointEqual 4 4) xs = 1 ↔ es = extra := fieldEval 5 5 fs rs 4 4
  have lower : evaluate (.composition ltTest ![atEndpoint (field 2) 1,atEndpoint (field 2) 0]) xs = 1 ↔
      low < high := by
    rw [binaryEval,endpoint,endpoint]
    change evaluate ltTest (run (field 2) r ::ᵥ run (field 2) q ::ᵥ nil) = 1 ↔ _
    simp only [q,r,fieldPacked]
    change evaluate ltTest (low ::ᵥ high ::ᵥ nil) = 1 ↔ _
    rw [exactLessThanEvaluation]
    split <;> simp_all
  change evaluate statAtomicNumbered xs = 1 ↔ _
  simp only [statAtomicNumbered,bothOne,qHeader,rHeader,true_and,head,annotation,base,more,lower]

private theorem five (fs : List Nat) (h : fs.length = 5) :
    ∃ a b c d e, fs = [a,b,c,d,e] := by
  rcases fs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨excess,rest⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem two (fs : List Nat) (h : fs.length = 2) :
    ∃ a b, fs = [a,b] := by
  rcases fs with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> simp_all

private theorem ordForward (Decl : Program 1) (fit : DeclarationTypeFit Decl) (q r : Nat)
    (h : evaluate (statAtomicOrdinary Decl) (q ::ᵥ r ::ᵥ nil) = 1) : markHere (q,r) = true := by
  simp only [statAtomicOrdinary,bothOne,endpoint] at h
  obtain ⟨fs,qView,qLen⟩ := (headerOne 4 2 q).1 h.1
  obtain ⟨rs,rView,rLen⟩ := (headerOne 5 5 r).1 h.2.1
  obtain ⟨f,bs,rfl⟩ := two fs qLen
  obtain ⟨g,ty,label,target,extra,rfl⟩ := five rs rLen
  have use := ordAt Decl fit f bs g ty label target extra
  rw [← codeOfNode qView,← codeOfNode rView] at use
  have passed := use.1 (by simpa only [statAtomicOrdinary,bothOne,endpoint] using h)
  simp only [markHere,qView,rView,Option.any_some,atomic,Bool.and_eq_true,beq_iff_eq]
  obtain ⟨a,b,c,d⟩ := passed
  exact ⟨⟨⟨a,b.symm⟩,c⟩,d⟩

private theorem numForward (q r : Nat)
    (h : evaluate statAtomicNumbered (q ::ᵥ r ::ᵥ nil) = 1) : markHere (q,r) = true := by
  simp only [statAtomicNumbered,bothOne,endpoint] at h
  obtain ⟨fs,qView,qLen⟩ := (headerOne 5 5 q).1 h.1
  obtain ⟨rs,rView,rLen⟩ := (headerOne 5 5 r).1 h.2.1
  obtain ⟨f,ty,high,bs,es,rfl⟩ := five fs qLen
  obtain ⟨g,written,low,target,extra,rfl⟩ := five rs rLen
  have use := numAt f ty high bs es g written low target extra
  rw [← codeOfNode qView,← codeOfNode rView] at use
  have passed := use.1 (by simpa only [statAtomicNumbered,bothOne,endpoint] using h)
  simp only [markHere,qView,rView,Option.any_some,atomic,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  obtain ⟨a,b,c,d,e⟩ := passed
  exact ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩

set_option maxHeartbeats 820000 in
theorem exact_StatAtomicNumeric : StatAtomicNumeric := by
  intro Decl fit q r
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact ordForward Decl fit q r h
    · exact numForward q r h
  · intro h
    unfold markHere at h
    cases qView : unpackNode q with
    | none => simp [qView] at h
    | some a =>
      cases rView : unpackNode r with
      | none => simp [qView,rView] at h
      | some b =>
        simp only [Prod.fst,Prod.snd,qView,rView,Option.any_some] at h
        unfold atomic at h
        split at h
        · left
          rw [codeOfNode qView,codeOfNode rView]
          apply (ordAt Decl fit _ _ _ _ _ _ _).2
          simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at h
          exact ⟨h.1,h.2.1.symm,h.2.2.1,h.2.2.2⟩
        · right
          rw [codeOfNode qView,codeOfNode rView]
          apply (numAt _ _ _ _ _ _ _ _ _ _).2
          simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using h
        · cases h

#print axioms exact_StatAtomicNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomNumericProofV1
