module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementTermRowsProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow atRaw)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalCoverSelectedValidityTargets (header layout)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowFieldAlgorithm (pack unpackNode)
open NumberedWindowAnnotationAlgorithm (annotations declaration arrow)
open NumberedWindowLexicalAlgorithm (requirements termNext termParts slot binder restrict join empty table)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (AnnotationFit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1

private def HeaderHit (tag arity raw : Nat) : Prop :=
  ∃ fs, unpackNode raw = some (tag,fs) ∧ fs.length = arity

private theorem routeBranch (tag arity i old : Nat) (ps : List.Vector Nat 2) (yes no : Program 4) :
    letI := Classical.propDecidable
    evaluate (branch (LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization.normalize
      (atRaw (header tag arity))) no yes) (i ::ᵥ old ::ᵥ ps) =
      if HeaderHit tag arity (i+1) then evaluate yes (i ::ᵥ old ::ᵥ ps)
      else evaluate no (i ::ᵥ old ::ᵥ ps) := by
  classical
  rw [evalBranch,evalNormalize,exact_LexicalRequirementAtRaw]
  have rule : evaluate (header tag arity) ((i+1) ::ᵥ nil) = 1 ↔ HeaderHit tag arity (i+1) :=
    exact_CoverHeaderUnpackNode tag arity (i+1)
  by_cases h : HeaderHit tag arity (i+1)
  · simp [h,rule.mpr h]
  · have off : evaluate (header tag arity) ((i+1) ::ᵥ nil) ≠ 1 := fun found => h (rule.mp found)
    simp [h,off]

private theorem comparePacked (left right : List Nat) :
    (pack left == pack right) = (left == right) := by
  by_cases h : left = right
  · simp [h]
  · have encoded : pack left ≠ pack right := fun same => h ((exact_LexicalPackedAnnotations left right).mp same)
    simp [h,encoded]

private theorem source (i tag : Nat) (fs : List Nat)
    (view : unpackNode (i+1) = some (tag,fs)) :
    (requirements (i+1)).1 = termParts (table (i+1)) tag fs := by
  simp [requirements,termNext,view]

set_option maxHeartbeats 760000 in
theorem exact_LexicalTermRequirementsAtRank (F Ann AnnArgs DeclArgs : Program 1)
    (fFit : OffLayoutRequirementFit F) (aFit : AnnotationFit Ann)
    (asFit : ArgumentAnnotationFit AnnArgs) (dFit : DeclarationArgumentFit DeclArgs)
    (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow requirementBase (requirementTableStep F Ann AnnArgs DeclArgs))
      (q ::ᵥ ps) = encodeRequirementRow q) :
    let old := evaluate (scratchTable requirementBase (requirementTableStep F Ann AnnArgs DeclArgs)) (i ::ᵥ ps)
    evaluate (requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)) (i ::ᵥ old ::ᵥ ps) =
      positiveRequirementCode (requirements (i+1)).1 := by
  classical
  intro old
  let xs := i ::ᵥ old ::ᵥ ps
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  have fieldRead (tag j : Nat) (fs : List Nat) (view : unpackNode (i+1) = some (tag,fs)) :
      evaluate (fieldAt j) xs = fs.getD j 0 := exact_LexicalRequirementField i old j tag ps fs view
  have past (tag j : Nat) (fs : List Nat) (view : unpackNode (i+1) = some (tag,fs))
      (member : fs.getD j 0 ∈ fs) :
      evaluate (termRequirements (fieldAt j)) xs = positiveRequirementCode (requirements (fs.getD j 0)).1 ∧
      evaluate (argsRequirements (fieldAt j)) xs = positiveRequirementCode (requirements (fs.getD j 0)).2 := by
    have bound := Nat.le_of_lt_succ (exact_LexicalRequirementFieldRank view member)
    have sub := exact_LexicalRequirementChild requirementBase stage (fieldAt j) i _ ps
      (fieldRead tag j fs view) bound
    have row := sub.trans (earlier (fs.getD j 0) bound)
    exact exact_LexicalRequirementProjections (earlierRequirements (fieldAt j)) xs (fs.getD j 0) row
  simp only [requirementTermRows,requirementRoute,routeBranch]
  by_cases h0 : HeaderHit 0 2 (i+1)
  · rw [if_pos h0]
    obtain ⟨fields,decoded,_⟩ := h0
    rw [source i 0 fields decoded]
    rfl
  rw [if_neg h0]
  by_cases h1 : HeaderHit 1 2 (i+1)
  · rw [if_pos h1]
    obtain ⟨fields,decoded,len⟩ := h1
    rw [exact_LexicalComposeTwo,fieldRead 1 1 fields decoded,fieldRead 1 0 fields decoded,
      exact_LexicalSingleton,source i 1 fields decoded]
    rfl
  rw [if_neg h1]
  by_cases h2 : HeaderHit 2 2 (i+1)
  · rw [if_pos h2]
    obtain ⟨fields,decoded,len⟩ := h2
    rcases fields with _ | ⟨dom,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    have read := (past 2 1 [dom,child] decoded (by simp)).1
    have rank : child < i+1 := exact_LexicalRequirementFieldRank decoded (by simp)
    rw [exact_LexicalComposeTwo,read,fieldRead 2 0 [dom,child] decoded,exact_LexicalBinder,
      source i 2 [dom,child] decoded]
    simp only [termParts,List.getD_cons_zero,List.getD_cons_succ,exact_LexicalRequirementSourceEarlier rank]
  rw [if_neg h2]
  by_cases h3 : HeaderHit 3 1 (i+1)
  · rw [if_pos h3]
    obtain ⟨fields,decoded,_⟩ := h3
    rw [source i 3 fields decoded]
    rfl
  rw [if_neg h3]
  by_cases h4 : HeaderHit 4 2 (i+1)
  · rw [if_pos h4]
    obtain ⟨fields,decoded,len⟩ := h4
    rcases fields with _ | ⟨head,_ | ⟨args,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    have read := (past 4 1 [head,args] decoded (by simp)).2
    have rank : args < i+1 := exact_LexicalRequirementFieldRank decoded (by simp)
    have equal :
        evaluate (eqRequirements (after AnnArgs (fieldAt 1)) (after DeclArgs (fieldAt 0))) xs =
          ((annotations args).2 == (declaration head).2).toNat := by
      rw [exact_LexicalCompare,exact_LexicalAfter,exact_LexicalAfter,
        fieldRead 4 1 [head,args] decoded,fieldRead 4 0 [head,args] decoded,asFit,dFit,comparePacked]
      rfl
    rw [ordinaryRequirements,source i 4 [head,args] decoded]
    simpa only [termParts,List.getD_cons_zero,List.getD_cons_succ,exact_LexicalRequirementSourceEarlier rank] using
      exact_LexicalRestrict _ _ xs _ _ equal read
  rw [if_neg h4]
  by_cases h5 : HeaderHit 5 5 (i+1)
  · rw [if_pos h5]
    obtain ⟨fields,decoded,len⟩ := h5
    rcases fields with _ | ⟨head,_ | ⟨ty,_ | ⟨index,_ | ⟨base,_ | ⟨extra,_ | ⟨spare,tail⟩⟩⟩⟩⟩⟩ <;>
      simp at len
    let fs := [head,ty,index,base,extra]
    have b := (past 5 3 fs decoded (by simp [fs])).2
    have e := (past 5 4 fs decoded (by simp [fs])).2
    have bs : base < i+1 := exact_LexicalRequirementFieldRank decoded (by simp)
    have es : extra < i+1 := exact_LexicalRequirementFieldRank decoded (by simp)
    have equal :
        evaluate (eqRequirements (after AnnArgs (fieldAt 3)) (after DeclArgs (fieldAt 0))) xs =
          ((annotations base).2 == (declaration head).2).toNat := by
      rw [exact_LexicalCompare,exact_LexicalAfter,exact_LexicalAfter,
        fieldRead 5 3 fs decoded,fieldRead 5 0 fs decoded,asFit,dFit]
      exact congrArg Bool.toNat (comparePacked _ _)
    have joined : evaluate (.composition joinRequirements ![argsRequirements (fieldAt 3),
        argsRequirements (fieldAt 4)]) xs =
        positiveRequirementCode (join (requirements base).2 (requirements extra).2) := by
      rw [exact_LexicalComposeTwo,b,e]
      exact exact_LexicalJoin _ _
    rw [numberedRequirements,source i 5 fs decoded]
    simpa only [fs,termParts,List.getD_cons_zero,List.getD_cons_succ,
      exact_LexicalRequirementSourceEarlier bs,exact_LexicalRequirementSourceEarlier es] using
        exact_LexicalRestrict _ _ xs _ _ equal joined
  rw [if_neg h5]
  by_cases h6 : HeaderHit 6 4 (i+1)
  · rw [if_pos h6]
    obtain ⟨fields,decoded,len⟩ := h6
    rcases fields with _ | ⟨dom,_ | ⟨cod,_ | ⟨fn,_ | ⟨arg,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
    let fs := [dom,cod,fn,arg]
    have f := (past 6 2 fs decoded (by simp [fs])).1
    have a := (past 6 3 fs decoded (by simp [fs])).1
    have fb : fn < i+1 := exact_LexicalRequirementFieldRank decoded (by simp)
    have ab : arg < i+1 := exact_LexicalRequirementFieldRank decoded (by simp)
    have arrowValue : evaluate (consOf (fieldAt 0) (fieldAt 1)) xs = arrow dom cod := by
      unfold consOf
      rw [NumberedWindowInternalFreshProbeDispatchProgramControlProof.compositeTwo,
        fieldRead 6 0 fs decoded,fieldRead 6 1 fs decoded]
      exact consValue dom cod
    have fcheck :
        evaluate (eqRequirements (after Ann (fieldAt 2)) (consOf (fieldAt 0) (fieldAt 1))) xs =
          ((annotations fn).1 == arrow dom cod).toNat := by
      rw [exact_LexicalCompare,exact_LexicalAfter,fieldRead 6 2 fs decoded,aFit,arrowValue]
      rfl
    have acheck :
        evaluate (eqRequirements (after Ann (fieldAt 3)) (fieldAt 0)) xs =
          ((annotations arg).1 == dom).toNat := by
      rw [exact_LexicalCompare,exact_LexicalAfter,fieldRead 6 3 fs decoded,fieldRead 6 0 fs decoded,aFit]
      rfl
    have fnPart := exact_LexicalRestrict _ _ xs _ _ fcheck f
    have argPart := exact_LexicalRestrict _ _ xs _ _ acheck a
    rw [auxiliaryRequirements,exact_LexicalComposeTwo,fnPart,argPart,exact_LexicalJoin,source i 6 fs decoded]
    simp only [fs,termParts,List.getD_cons_zero,List.getD_cons_succ,
      exact_LexicalRequirementSourceEarlier fb,exact_LexicalRequirementSourceEarlier ab]
  rw [if_neg h6,exact_LexicalRequirementAtRaw]
  apply fFit
  intro tag arity listed accepted
  have hit : HeaderHit tag arity (i+1) := (exact_CoverHeaderUnpackNode tag arity (i+1)).mp accepted
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h | h | h <;> cases h
  · exact h0 hit
  · exact h1 hit
  · exact h2 hit
  · exact h3 hit
  · exact h4 hit
  · exact h5 hit
  · exact h6 hit

#print axioms exact_LexicalTermRequirementsAtRank

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementTermRowsProofV1
