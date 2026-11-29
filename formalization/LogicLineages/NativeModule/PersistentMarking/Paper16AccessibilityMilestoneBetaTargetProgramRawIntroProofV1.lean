module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAuxShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphValueProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeValue)
open ID1Completion.InternalControlGraphValueProof (equalsOneZeroValue)
open LogicLineages.ComputabilityKnowledge GorbowVerifierNormalization
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawRunRootChecks (exact_OpenRootOwnRun)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchNumericProof (route root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary functionLambdaHeader)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux auxiliaryFallback)
open NumberedWindowInternalLiteralAtomicAuxShapeProof (exact_OpenAuxiliaryNotAtoms)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest guardedRaw)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot atomicFallback rootBottomComparison)
open NumberedWindowInternalLiteralAtomicRawIntroProof (exact_OpenLiteralGuardedRawNonAtom)
open NumberedWindowInternalLiteralAuxiliaryAtomicTypedRawProof (auxiliaryAtomicTypedRaw)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralDualTypedRawProof (dualTypedRaw exact_OpenDualTypedRawIntro)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1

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

private theorem literalGuard (tag arity : Nat) (q r out : OTerm α)
    (seen : D B Γ (unary (nodeGood (literal 1 tag) arity) out betaPayload)) :
    D B Γ (programGraph (NumberedWindowInternalLiteralRootDispatchNumericProof.guard tag arity) out ![q,betaPayload,r]) := by
  unfold NumberedWindowInternalLiteralRootDispatchNumericProof.guard
  apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1]
    out ![q,betaPayload,r] ![betaPayload] seen
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![q,betaPayload,r]

private theorem beforeBeta (leaf : Nat → Program 3) (q r : OTerm α)
    (prior tail : List (Nat × Nat)) (early : ∀ p ∈ prior, p.1 < 6)
    (hit : D B Γ (bit (route leaf tail) ![q,betaPayload,r])) :
    D B Γ (bit (route leaf (prior ++ tail)) ![q,betaPayload,r]) := by
  induction prior with
  | nil => exact hit
  | cons item rest ih =>
      obtain ⟨tag,arity⟩ := item
      let xs : Fin 3 → OTerm α := ![q,betaPayload,r]
      have lower := numeralLess (B := B) (Γ := Γ) (α := α) tag 6
        (early (tag,arity) List.mem_cons_self)
      have reject := nodeTagReject tag arity (numeral 6) []
        (rejectBackwardOrder (numeral 6) (numeral tag) lower)
      have raw : D B Γ (programGraph (NumberedWindowInternalLiteralRootDispatchNumericProof.guard tag arity) z xs) :=
        literalGuard tag arity q r z reject
      have gate := normalizeValue (NumberedWindowInternalLiteralRootDispatchNumericProof.guard tag arity) z z xs equalsOneZeroValue raw
      exact zeroBranchIntro (normalize (NumberedWindowInternalLiteralRootDispatchNumericProof.guard tag arity)) (route leaf (rest ++ tail))
        (leaf tag) (suc z) xs gate (ih (fun p hp => early p (List.mem_cons_of_mem _ hp)))

private theorem literalRootFromLeaf (leaf : Nat → Program 3) (q r : OTerm α)
    (aux : D B Γ (bit sourceIsAux ![q,betaPayload,r]))
    (beta : D B Γ (bit (leaf 6) ![q,betaPayload,r]))
    (header : D B Γ (bit functionLambdaHeader ![q,betaPayload,r])) :
    D B Γ (bit (root (leafAtAuxiliary leaf)) ![q,betaPayload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,betaPayload,r]
  let atLeaf := leafAtAuxiliary leaf
  have matched : D B Γ (bit (atLeaf 6) xs) :=
    successorBranchIntro sourceIsAux (leaf 6) (conjunction (leaf 6) functionLambdaHeader)
      (suc z) z xs aux (conjunctionAccept (leaf 6) functionLambdaHeader xs beta header)
  have payload : D B Γ (unary (nodeGood (literal 1 6) 0) (suc z) (betaPayload : OTerm α)) :=
    (packedNode (literal 1 6) (numeral 6) [] (literalGraph 6 ![betaPayload])).1
  have guardAt : D B Γ (bit (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 6 0) xs) :=
    literalGuard 6 0 q r (suc z) payload
  have tail : D B Γ (bit (route atLeaf [(6,0),(7,0)]) xs) :=
    successorBranchIntro (normalize (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 6 0)) (route atLeaf [(7,0)]) (atLeaf 6)
      (suc z) z xs (normalizeAccept (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 6 0) xs guardAt) matched
  exact beforeBeta atLeaf q r [(0,1),(1,0),(2,3),(3,0),(4,1),(5,0)] [(6,0),(7,0)]
    (by
      intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) tail

theorem exact_BetaRawRootIntro : BetaRawRootIntro := by
  intro C s rawBase base leaf other rawT V T B α Γ ctx ty q r tape A Z
    aux beta header sourceValid targetValid sourceOld targetOld sourceStrict targetStrict
  let P := root (leafAtAuxiliary leaf)
  let F := fallback other
  let Q := atomicRoot P
  let G := auxiliaryFallback (atomicFallback F)
  let w : OTerm α := rootWitnessTerm betaPayload
  have rootCall : D B Γ (bit P tape) := literalRootFromLeaf leaf q r aux beta header
  obtain ⟨excluded⟩ := exact_OpenAuxiliaryNotAtoms q betaPayload r aux
  have noFree : D B Γ (unary freeTest z q) := ⟨Derivation.conjunctionLeft excluded⟩
  have noBottom : D B Γ (unary bottomTest z q) := ⟨Derivation.conjunctionRight excluded⟩
  have ordinary : D B Γ (bit (branch (onRaw bottomTest 0) P (constantZero 3)) tape) :=
    zeroBranchIntro (onRaw bottomTest 0) P (constantZero 3) (suc z) tape
      (onTape bottomTest 0 z tape noBottom) rootCall
  have whole : D B Γ (bit Q tape) :=
    zeroBranchIntro (onRaw freeTest 0) (branch (onRaw bottomTest 0) P (constantZero 3))
      (conjunction P rootBottomComparison) (suc z) tape (onTape freeTest 0 z tape noFree) ordinary
  obtain ⟨rootLogic⟩ := exact_OpenRootOwnRun B Q G α q betaPayload r
  obtain ⟨run⟩ := closedApply ⟨Derivation.conjunctionLeft rootLogic⟩ whole
  obtain ⟨row⟩ := exact_OpenTypedRaw5 B Q G A V α Γ ctx ty q w r
  obtain ⟨sv⟩ := sourceValid
  obtain ⟨tv⟩ := targetValid
  obtain ⟨so⟩ := sourceOld
  obtain ⟨targetPaid⟩ := targetOld
  have old : D B Γ (programGraph (auxiliaryAtomicTypedRaw P F A V) (suc z) ![ctx,ty,q,w,r]) :=
    ⟨Derivation.implicationElimination (Derivation.conjunctionRight row)
      (Derivation.conjunctionIntroduction
        (Derivation.conjunctionIntroduction (Derivation.conjunctionIntroduction sv tv) run)
        (Derivation.conjunctionIntroduction so targetPaid))⟩
  have dual := exact_OpenDualTypedRawIntro P F A Z V ctx ty q w r old sourceStrict targetStrict
  exact exact_OpenLiteralGuardedRawNonAtom (strictDualRaw C s leaf other rawBase base rawT V T)
    ![ctx,ty,q,w,r] dual noFree noBottom

#print axioms exact_BetaRawRootIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroProofV1
