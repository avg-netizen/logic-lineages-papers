module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCodecLaws
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open InternalEqualityTestEvaluationProof
  (exactPredecessorEvaluation vectorThree)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (pack unpackNode packNode)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticNodeProof (nodeBelow)
open NumberedWindowArithmeticCodecLaws (pairBounds)
open NumberedWindowInternalSparsePathEnvelope (nodeGood run field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt flagOfCell headTailOfCell)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalConsOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (unaryValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1 (exact_SingletonMatrixRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsTargetsV1

private def prevKey (depth raw : Nat) := pair depth raw - 1

private abbrev atParent (bound : Program 3) (input depth raw : Nat) :=
  matrixTapeValue bound input (prevKey depth raw)

private theorem keyPositive (depth raw : Nat) (positive : 0 < raw) :
    0 < pair depth raw :=
  Nat.lt_of_lt_of_le positive (pairBounds depth raw).2

private theorem succKey (depth raw : Nat) (positive : 0 < pair depth raw) :
    pair depth raw = prevKey depth raw + 1 := by
  unfold prevKey
  omega

private theorem nodePositive (tag : Nat) (fields : List Nat) : 0 < packNode tag fields := by
  unfold packNode
  omega

private theorem keyAtNode (depth tag : Nat) (fields : List Nat) :
    pair depth (packNode tag fields) = prevKey depth (packNode tag fields) + 1 :=
  succKey depth (packNode tag fields) (keyPositive depth _ (nodePositive tag fields))

private theorem itReads (bound : Program 3) (input depth raw : Nat)
    (key : pair depth raw = prevKey depth raw + 1) (tag i : Nat) (fields : List Nat)
    (report : unpackNode raw = some (tag,fields)) (index : i < fields.length) :
    evaluate (matrixField i) (atParent bound input depth raw) = fields.getD i 0 := by
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) key
  rw [matrixField,unaryValue,keys.2]
  exact exact_MatrixNumericField raw tag i fields report index

private theorem parentField (bound : Program 3) (input depth tag i : Nat) (fields : List Nat)
    (index : i < fields.length) :
    evaluate (matrixField i) (atParent bound input depth (packNode tag fields)) = fields.getD i 0 :=
  itReads bound input depth (packNode tag fields) (keyAtNode depth tag fields) tag i fields
    (nodePacked tag fields) index

private theorem nodeBit (tag arity raw : Nat) :
    run (nodeGood (literal 1 tag) arity) raw = 0 ∨
      run (nodeGood (literal 1 tag) arity) raw = 1 := by
  unfold run nodeGood
  rw [actualConjunctionEvaluation]
  split <;> simp

private theorem stageProbe (bound : Program 3) (input depth raw tag : Nat) (fields : List Nat)
    (key : pair depth raw = prevKey depth raw + 1) (read : unpackNode raw = some (tag,fields))
    (tag₀ arity : Nat) :
    evaluate (matrixTermProbe tag₀ arity) (atParent bound input depth raw) =
      if tag = tag₀ ∧ fields.length = arity then 1 else 0 := by
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) key
  rw [matrixTermProbe,unaryValue,keys.2]
  have check := nodeArity (literal 1 tag₀) arity raw tag₀ (literalEvaluation 1 tag₀ (raw ::ᵥ nil))
  by_cases selected : tag = tag₀ ∧ fields.length = arity
  · rw [if_pos selected]
    exact check.mpr ⟨fields,by simpa only [selected.1] using read,selected.2⟩
  · rw [if_neg selected]
    rcases nodeBit tag₀ arity raw with no | yes
    · exact no
    · obtain ⟨values,same,len⟩ := check.mp yes
      obtain ⟨left,right⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans same))
      exact False.elim (selected ⟨left,by simpa only [← right] using len⟩)

private def routeValue (tape : List.Vector Nat 4) (tag arity : Nat) :
    List (Nat × Nat × Program 4) → Nat
  | [] => 0
  | (key,size,run)::rest => if tag = key ∧ arity = size then evaluate run tape else routeValue tape tag arity rest

private theorem atRoute (bound : Program 3) (input depth raw tag : Nat) (fields : List Nat)
    (key : pair depth raw = prevKey depth raw + 1) (read : unpackNode raw = some (tag,fields))
    (rows : List (Nat × Nat × Program 4)) :
    evaluate (matrixRoute rows) (atParent bound input depth raw) =
      routeValue (atParent bound input depth raw) tag fields.length rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
      obtain ⟨tag₀,n,P⟩ := row
      rw [matrixRoute,evalBranch,stageProbe bound input depth raw tag fields key read,routeValue]
      by_cases selected : tag = tag₀ ∧ fields.length = n
      · simp [selected]
      · simp [selected,ih]

private theorem atNode (bound : Program 3) (input depth tag : Nat) (fields : List Nat) :
    matrixTermValue bound input depth (packNode tag fields) =
      routeValue (atParent bound input depth (packNode tag fields))
        tag fields.length (matrixTermCases bound) := by
  let raw := packNode tag fields
  have key := keyAtNode depth tag fields
  exact ((exact_MatrixNumericParts bound input depth raw (prevKey depth raw) key).1).trans
    (atRoute bound input depth raw tag fields key (nodePacked tag fields) (matrixTermCases bound))

private theorem childEarlier (depth tag : Nat) (fields : List Nat) (child : Nat) (slot : child ∈ fields) :
    pair depth child ≤ prevKey depth (packNode tag fields) := by
  have rawBelow : child < packNode tag fields := by
    rw [← exact_ExactTaggedNodeCodec.1]
    exact nodeBelow tag fields child slot
  have prior := exact_SingletonMatrixRank.1 depth child (packNode tag fields) rawBelow
  unfold prevKey
  omega

private theorem termChild (bound : Program 3) (d q : Program 4) (input depth raw childDepth childRaw : Nat)
    (depthRead : evaluate d (atParent bound input depth raw) = childDepth)
    (rawRead : evaluate q (atParent bound input depth raw) = childRaw)
    (before : pair childDepth childRaw ≤ prevKey depth raw) :
    evaluate (matrixChildTerm d q) (atParent bound input depth raw) =
      matrixTermValue bound input childDepth childRaw := by
  rw [matrixChildTerm,unaryValue,exact_MatrixNumericLookup bound d q input
    (prevKey depth raw) childDepth childRaw depthRead rawRead before]
  rfl

private theorem argsChild (bound : Program 3) (d q : Program 4) (input depth raw childDepth childRaw : Nat)
    (depthRead : evaluate d (atParent bound input depth raw) = childDepth)
    (rawRead : evaluate q (atParent bound input depth raw) = childRaw)
    (before : pair childDepth childRaw ≤ prevKey depth raw) :
    evaluate (matrixChildArgs d q) (atParent bound input depth raw) =
      matrixArgsValue bound input childDepth childRaw := by
  rw [matrixChildArgs,unaryValue,exact_MatrixNumericLookup bound d q input
    (prevKey depth raw) childDepth childRaw depthRead rawRead before]
  rfl

private theorem emitter (tag : Nat) (fields : List (Program 4)) (xs : List.Vector Nat 4) :
    evaluate (matrixNode tag fields) xs = packNode tag (fields.map (fun p => evaluate p xs)) := by
  have payload : ∀ ps : List (Program 4),
      evaluate (ps.foldr NumberedWindowInternalFreshProbeEmitter.consOf (constantZero 4)) xs =
        pack (ps.map (fun p => evaluate p xs)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr_cons,List.map_cons,evalConsOf,ih,pack]
  rw [matrixNode,evalConsOf,literalEvaluation,payload,packNode]

private theorem retainAt (bound : Program 3) (input depth tag : Nat) (fields : List Nat)
    (kept : routeValue (atParent bound input depth (packNode tag fields))
      tag fields.length (matrixTermCases bound) =
      evaluate matrixRaw (atParent bound input depth (packNode tag fields))) :
    matrixTermValue bound input depth (packNode tag fields) = packNode tag fields := by
  rw [atNode,kept]
  exact (exact_MatrixNumericKeys bound input depth (packNode tag fields)
    (prevKey depth (packNode tag fields)) (keyAtNode depth tag fields)).2

private theorem boundRow (bound : Program 3) (input depth ty i : Nat) :
    matrixTermValue bound input depth (packNode 1 [ty,i]) =
      (evaluate bound (input ::ᵥ depth ::ᵥ packNode 1 [ty,i] ::ᵥ nil)).pred := by
  let raw := packNode 1 [ty,i]
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 1 [ty,i])
  rw [atNode]
  change evaluate (matrixBound bound) xs = _
  rw [matrixBound,unaryValue]
  unfold run
  rw [exactPredecessorEvaluation]
  congr 1
  rw [evaluate,vectorThree]
  change evaluate bound (input ::ᵥ evaluate matrixDepth xs ::ᵥ evaluate matrixRaw xs ::ᵥ nil) = _
  rw [keys.1,keys.2]

private theorem lambdaRow (bound : Program 3) (input depth ty body : Nat) :
    matrixTermValue bound input depth (packNode 2 [ty,body]) =
      packNode 2 [ty,matrixTermValue bound input (depth+1) body] := by
  let raw := packNode 2 [ty,body]
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 2 [ty,body])
  have bump : evaluate (unaryAfter .succ matrixDepth) xs = depth+1 := by
    rw [unaryValue,keys.1]
    rfl
  have earlier : pair (depth+1) body ≤ prevKey depth raw := by
    have smaller := exact_SingletonMatrixRank.2 depth ty body
    unfold prevKey
    omega
  have child := termChild bound (unaryAfter .succ matrixDepth) (matrixField 1)
    input depth raw (depth+1) body bump (parentField bound input depth 2 1 [ty,body] (by decide)) earlier
  rw [atNode]
  change evaluate matrixLambda xs = _
  rw [matrixLambda,emitter]
  simp only [List.map_cons,List.map_nil,parentField bound input depth 2 0 [ty,body] (by decide),child]
  rfl

private theorem ordinaryRow (bound : Program 3) (input depth head args : Nat) :
    matrixTermValue bound input depth (packNode 4 [head,args]) =
      packNode 4 [head,matrixArgsValue bound input depth args] := by
  let raw := packNode 4 [head,args]
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 4 [head,args])
  have child := argsChild bound matrixDepth (matrixField 1) input depth raw depth args keys.1
    (parentField bound input depth 4 1 [head,args] (by decide))
    (childEarlier depth 4 [head,args] args (by simp))
  rw [atNode]
  change evaluate matrixOrdinary xs = _
  rw [matrixOrdinary,emitter]
  simp only [List.map_cons,List.map_nil,parentField bound input depth 4 0 [head,args] (by decide),child]
  rfl

private theorem numberedRow (bound : Program 3) (input depth head ty id left right : Nat) :
    matrixTermValue bound input depth (packNode 5 [head,ty,id,left,right]) =
      packNode 5 [head,ty,id,matrixArgsValue bound input depth left,matrixArgsValue bound input depth right] := by
  let fields := [head,ty,id,left,right]
  let raw := packNode 5 fields
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 5 fields)
  have l := argsChild bound matrixDepth (matrixField 3) input depth raw depth left keys.1
    (parentField bound input depth 5 3 fields (by decide))
    (childEarlier depth 5 fields left (by simp [fields]))
  have r := argsChild bound matrixDepth (matrixField 4) input depth raw depth right keys.1
    (parentField bound input depth 5 4 fields (by decide))
    (childEarlier depth 5 fields right (by simp [fields]))
  rw [atNode]
  change evaluate matrixNumbered xs = _
  rw [matrixNumbered,emitter]
  simp only [List.map_cons,List.map_nil,parentField bound input depth 5 0 fields (by decide),
    parentField bound input depth 5 1 fields (by decide),parentField bound input depth 5 2 fields (by decide),l,r]
  rfl

private theorem auxiliaryRow (bound : Program 3) (input depth dom cod fn arg : Nat) :
    matrixTermValue bound input depth (packNode 6 [dom,cod,fn,arg]) =
      packNode 6 [dom,cod,matrixTermValue bound input depth fn,matrixTermValue bound input depth arg] := by
  let fields := [dom,cod,fn,arg]
  let raw := packNode 6 fields
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 6 fields)
  have f := termChild bound matrixDepth (matrixField 2) input depth raw depth fn keys.1
    (parentField bound input depth 6 2 fields (by decide))
    (childEarlier depth 6 fields fn (by simp [fields]))
  have a := termChild bound matrixDepth (matrixField 3) input depth raw depth arg keys.1
    (parentField bound input depth 6 3 fields (by decide))
    (childEarlier depth 6 fields arg (by simp [fields]))
  rw [atNode]
  change evaluate matrixAuxiliary xs = _
  rw [matrixAuxiliary,emitter]
  simp only [List.map_cons,List.map_nil,parentField bound input depth 6 0 fields (by decide),
    parentField bound input depth 6 1 fields (by decide),f,a]
  rfl

private theorem emptyArgs (bound : Program 3) (input depth : Nat) :
    matrixArgsValue bound input depth 0 = 0 := by
  by_cases emptyKey : pair depth 0 = 0
  · rw [matrixArgsValue,exact_MatrixNumericRow,emptyKey,rowZero]
    rfl
  · have key := succKey depth 0 (Nat.pos_of_ne_zero emptyKey)
    have keys := exact_MatrixNumericKeys bound input depth 0 (prevKey depth 0) key
    rw [(exact_MatrixNumericParts bound input depth 0 (prevKey depth 0) key).2,
      matrixArgs,evalBranch,unaryValue,keys.2]
    rfl

private theorem packedArgs (bound : Program 3) (input depth head tail : Nat) :
    matrixArgsValue bound input depth (pair head tail + 1) =
      pair (matrixTermValue bound input depth head) (matrixArgsValue bound input depth tail) + 1 := by
  let raw := pair head tail + 1
  let prev := prevKey depth raw
  let xs := atParent bound input depth raw
  have key := succKey depth raw (keyPositive depth raw (by exact Nat.zero_lt_succ _))
  have keys := exact_MatrixNumericKeys bound input depth raw prev key
  have shape := cellAt head tail
  have reads := headTailOfCell shape
  have first : evaluate (unaryAfter cellHead matrixRaw) xs = head := by
    rw [unaryValue,keys.2]
    exact reads.1
  have second : evaluate (unaryAfter cellTail matrixRaw) xs = tail := by
    rw [unaryValue,keys.2]
    exact reads.2
  have before₁ : pair depth head ≤ prev := by
    have smaller := exact_SingletonMatrixRank.1 depth head raw (Nat.lt_succ_of_le (pairBounds head tail).1)
    dsimp only [prev,prevKey]
    omega
  have before₂ : pair depth tail ≤ prev := by
    have smaller := exact_SingletonMatrixRank.1 depth tail raw (Nat.lt_succ_of_le (pairBounds head tail).2)
    dsimp only [prev,prevKey]
    omega
  have left := termChild bound matrixDepth (unaryAfter cellHead matrixRaw) input depth raw depth head
    keys.1 first before₁
  have right := argsChild bound matrixDepth (unaryAfter cellTail matrixRaw) input depth raw depth tail
    keys.1 second before₂
  rw [(exact_MatrixNumericParts bound input depth raw prev key).2,matrixArgs,evalBranch,unaryValue,
    keys.2,flagOfCell shape]
  simp only [Nat.one_ne_zero,if_false,evalConsOf,left,right]

theorem exact_MatrixNumericRows : ExactMatrixNumericRows := by
  intro bound input depth
  exact ⟨fun ty name => retainAt bound input depth 0 [ty,name] rfl,
    boundRow bound input depth,lambdaRow bound input depth,
    fun ty => retainAt bound input depth 3 [ty] rfl,
    ordinaryRow bound input depth,numberedRow bound input depth,auxiliaryRow bound input depth,
    emptyArgs bound input depth,packedArgs bound input depth⟩

#print axioms exact_MatrixNumericRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV1
