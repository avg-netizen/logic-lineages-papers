module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOwnTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphValueProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOwnProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeValue)
open ID1Completion.InternalControlGraphValueProof (equalsOneZeroValue)
open LogicLineages.ComputabilityKnowledge GorbowVerifierNormalization
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (route root)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest emitRawBottom)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm freeReports)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot rootBottomComparison)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary targetBottom)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal zeroAt)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalSparseRawRunRootChecks (exact_OpenRootOwnRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOpenProofV1 (exact_FreeBottomLeafOpen)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOwnTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem numeralLess (a b : Nat) (less : a < b) :
    D B Γ (ltF (numeral a : OTerm α) (numeral b)) := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => omega
      | succ b => exact zeroBelowSuccessor (numeral b)
  | succ a ih =>
      cases b with
      | zero => omega
      | succ b => exact successorOrder (numeral a) (numeral b) (ih b (Nat.lt_of_succ_lt_succ less))

private theorem payloadGuard (tag arity : Nat) (q r out : OTerm α)
    (seen : D B Γ (unary (nodeGood (literal 1 tag) arity) out freeBottomPayload)) :
    D B Γ (programGraph (NumberedWindowInternalLiteralRootDispatchNumericProof.guard tag arity)
      out ![q,freeBottomPayload,r]) := by
  unfold NumberedWindowInternalLiteralRootDispatchNumericProof.guard
  apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1]
    out ![q,freeBottomPayload,r] ![freeBottomPayload] seen
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![q,freeBottomPayload,r]

private theorem skipEarly (leaf : Nat → Program 3) (q r : OTerm α)
    (prior tail : List (Nat × Nat)) (early : ∀ p ∈ prior, p.1 < 7)
    (hit : D B Γ (bit (route leaf tail) ![q,freeBottomPayload,r])) :
    D B Γ (bit (route leaf (prior ++ tail)) ![q,freeBottomPayload,r]) := by
  induction prior with
  | nil => exact hit
  | cons item rest ih =>
      obtain ⟨tag,arity⟩ := item
      let xs : Fin 3 → OTerm α := ![q,freeBottomPayload,r]
      let test := NumberedWindowInternalLiteralRootDispatchNumericProof.guard tag arity
      have lower := numeralLess (B := B) (Γ := Γ) (α := α) tag 7
        (early (tag,arity) List.mem_cons_self)
      have reject := nodeTagReject tag arity (numeral 7) []
        (rejectBackwardOrder (numeral 7) (numeral tag) lower)
      have raw : D B Γ (programGraph test z xs) := payloadGuard tag arity q r z reject
      have gate := normalizeValue test z z xs equalsOneZeroValue raw
      exact zeroBranchIntro (normalize test) (route leaf (rest ++ tail)) (leaf tag)
        (suc z) xs gate (ih (fun p hp => early p (List.mem_cons_of_mem _ hp)))

private theorem bottomGraph (ty n : OTerm α) :
    D B Γ (unary emitRawBottom (bottomTerm ty) (freeTerm ty n)) := by
  let x := freeTerm ty n
  let xs : Fin 1 → OTerm α := ![x]
  have nilCode : D B Γ (unary (zeroAt 1) z x) := literalGraph 0 xs
  have typed := (freeReports (B := B) (Γ := Γ) ty n).2
  have fields := consOfGraph (field 0) (zeroAt 1) ty z xs typed nilCode
  exact consOfGraph (literal 1 3) (consOf (field 0) (zeroAt 1)) (numeral 3) (rawCons ty z)
    xs (literalGraph 3 xs) fields

theorem exact_FreeBottomOwnRun : FreeBottomOwnRun := by
  intro T leaf other B α Γ ty n typed
  let q := freeTerm ty n
  let w : OTerm α := freeBottomPayload
  let r := bottomTerm ty
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let L := freeBottomFront T leaf
  let P := root (leafAtAuxiliary L)
  have leafCall : D B Γ (bit (L 7) xs) := exact_FreeBottomLeafOpen T leaf B α Γ ty n typed
  have nonAux : D B Γ (programGraph sourceIsAux z xs) := by
    have less := numeralLess (B := B) (Γ := Γ) (α := α) 0 6 (by decide)
    have noAux : D B Γ (unary termShape z q) :=
      nodeTagReject 6 4 z [ty,n] (rejectBackwardOrder z (numeral 6) less)
    exact onTape termShape 0 z xs noAux
  have auxLeafCall : D B Γ (bit (leafAtAuxiliary L 7) xs) :=
    zeroBranchIntro sourceIsAux (L 7) (conjunction (L 7) targetBottom) (suc z) xs nonAux leafCall
  have payload : D B Γ (unary (nodeGood (literal 1 7) 0) (suc z) w) :=
    (packedNode (literal 1 7) (numeral 7) [] (literalGraph 7 ![w])).1
  let test := NumberedWindowInternalLiteralRootDispatchNumericProof.guard 7 0
  have guardAt : D B Γ (bit test xs) := payloadGuard 7 0 q r (suc z) payload
  have tail : D B Γ (bit (route (leafAtAuxiliary L) [(7,0)]) xs) :=
    successorBranchIntro (normalize test) (constantZero 3) (leafAtAuxiliary L 7) (suc z) z xs
      (normalizeAccept test xs guardAt) auxLeafCall
  have rootCall : D B Γ (bit P xs) := by
    apply skipEarly (leafAtAuxiliary L) q r [(0,1),(1,0),(2,3),(3,0),(4,1),(5,0),(6,0)] [(7,0)] _ tail
    intro p valid
    simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
    rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have rawBottom : D B Γ (bit rootBottomComparison xs) := by
    unfold rootBottomComparison
    rw [exact_DispatchControlAST.2.2.2.1]
    apply compositionValue equalityTest ![.projection 2,onRaw emitRawBottom 0] (suc z) xs ![r,r]
      (equalitySelf r)
    intro i
    exact Fin.cases (projectionValue 2 xs)
      (Fin.cases (onTape emitRawBottom 0 r xs (bottomGraph ty n)) (fun j => Fin.elim0 j)) i
  have isFree : D B Γ (bit (onRaw freeTest 0) xs) :=
    onTape freeTest 0 (suc z) xs (freeReports ty n).1
  have accepted : D B Γ (bit (atomicRoot P) xs) :=
    successorBranchIntro (onRaw freeTest 0) (branch (onRaw bottomTest 0) P (constantZero 3))
      (conjunction P rootBottomComparison) (suc z) z xs isFree
      (conjunctionAccept P rootBottomComparison xs rootCall rawBottom)
  obtain ⟨logical⟩ := exact_OpenRootOwnRun B (atomicRoot P) (fullLambdaFallback other) α q w r
  exact closedApply ⟨Derivation.conjunctionLeft logical⟩ accepted

#print axioms exact_FreeBottomOwnRun

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOwnProofV1
