module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue headTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot termShape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (termReports onTape)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralBetaLeafProof
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenPredOneSuccessor)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationSeed rawInstance)
open Paper16AccessibilityMilestoneBetaTargetProgramLeafTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lambdaReports (fn bind body : OTerm α)
    (identified : D B Γ (eqn fn (rawLambdaTerm bind body))) :
    D B Γ (unary rawLambdaShape (suc z) fn) ∧
      D B Γ (unary (field 0) bind fn) ∧ D B Γ (unary (field 1) body fn) := by
  let lam := rawLambdaTerm bind body
  obtain ⟨good,fields⟩ := packedNode (literal 1 2) (numeral 2) [bind,body]
    (literalGraph (body := B) (Γ := Γ) 2 ![lam])
  refine ⟨?_,?_,?_⟩
  · exact headTransport rawLambdaShape (suc z) lam fn Fin.elim0 (identified.map symm) good
  · exact headTransport (field 0) bind lam fn Fin.elim0 (identified.map symm) fields.1
  · exact headTransport (field 1) body lam fn Fin.elim0 (identified.map symm) fields.2.1

private theorem lambdaSlot (n : Nat) (q payload r fn v : OTerm α)
    (readFn : D B Γ (programGraph rawFunction fn ![q,payload,r]))
    (readField : D B Γ (unary (field n) v fn)) :
    D B Γ (programGraph (lambdaField n) v ![q,payload,r]) := by
  apply compositionValue (field n) (fun _ : Fin 1 => rawFunction)
    v ![q,payload,r] ![fn] readField
  intro i
  obtain rfl := Fin.eq_zero i
  exact readFn

private theorem runOnSeed (U : Program 2) (dom cod fn arg body payload last r : OTerm α)
    (readBody : D B Γ (unary (field 1) body fn))
    (run : D B Γ (programGraph U (suc r) ![arg,body])) :
    D B Γ (programGraph (instanceAt U) (suc r) ![auxiliaryTerm dom cod fn arg,payload,last]) := by
  let q := auxiliaryTerm dom cod fn arg
  let xs : Fin 3 → OTerm α := ![q,payload,last]
  obtain ⟨_,parts⟩ := termReports (body := B) (Γ := Γ) dom cod fn arg
  have readFn : D B Γ (programGraph rawFunction fn xs) :=
    onTape (field 2) 0 fn xs parts.2.2.1
  have fromArg : D B Γ (programGraph (frameSlot 3 0) arg xs) :=
    onTape (field 3) 0 arg xs parts.2.2.2.1
  have fromBody := lambdaSlot 1 q payload last fn body readFn readBody
  apply compositionValue U ![frameSlot 3 0,lambdaField 1] (suc r) xs ![arg,body] run
  intro i
  exact Fin.cases fromArg (Fin.cases fromBody (fun k => Fin.elim0 k)) i

theorem exact_CanonicalRawInstance : CanonicalRawInstance := by
  intro U B α Γ x u w dom cod fn arg bind body r q parsed lam ran
  let xs : Fin 3 → OTerm α := ![x,u,w]
  let lifted := Program.composition (instanceAt U) ![applicationSeed,constantZero 3,constantZero 3]
  have selectedRun := runOnSeed U dom cod fn arg body z z r (lambdaReports fn bind body lam).2.2 ran
  have invoked : D B Γ (programGraph lifted (suc r) xs) := by
    apply compositionValue (instanceAt U) ![applicationSeed,constantZero 3,constantZero 3]
      (suc r) xs ![q,z,z] selectedRun
    intro i
    exact Fin.cases parsed (Fin.cases (constantZeroValue xs)
      (Fin.cases (constantZeroValue xs) (fun k => Fin.elim0 k))) i
  apply compositionValue predOne ![lifted] r xs ![suc r] (exact_OpenPredOneSuccessor r)
  intro i
  obtain rfl := Fin.eq_zero i
  exact invoked

theorem exact_CanonicalBetaLeaf : CanonicalBetaLeaf := by
  intro V U leaves B α Γ dom cod fn arg body r q valid resultValid lam ran
  let p : OTerm α := betaPayload
  let xs : Fin 3 → OTerm α := ![q,p,r]
  obtain ⟨shape,parts⟩ := termReports (body := B) (Γ := Γ) dom cod fn arg
  obtain ⟨lambdaShape,readBinder,readBody⟩ := lambdaReports fn dom body lam
  have fnAt : D B Γ (programGraph rawFunction fn xs) :=
    onTape (field 2) 0 fn xs parts.2.2.1
  have sourceTest : D B Γ (bit sourceIsAux xs) := onTape termShape 0 (suc z) xs shape
  have functionTest : D B Γ (bit functionShape xs) := by
    apply compositionValue rawLambdaShape (fun _ : Fin 1 => rawFunction) (suc z)
      xs ![fn] lambdaShape
    intro i
    obtain rfl := Fin.eq_zero i
    exact fnAt
  have sourceDom : D B Γ (programGraph (frameSlot 0 0) dom xs) :=
    onTape (field 0) 0 dom xs parts.1
  have binder := lambdaSlot 0 q p r fn dom fnAt readBinder
  have agreement : D B Γ (bit domainMatch xs) := by
    apply compositionValue equalityTest ![frameSlot 0 0,lambdaField 0] (suc z)
      xs ![dom,dom] (equalitySelf dom)
    intro i
    exact Fin.cases sourceDom (Fin.cases binder (fun k => Fin.elim0 k)) i
  have userRun := runOnSeed U dom cod fn arg body p r r readBody ran
  have next : D B Γ (programGraph nextCode (suc r) xs) := by
    apply compositionValue .succ (fun _ : Fin 1 => .projection 2) (suc r)
      xs ![r] (successorValue ![r])
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 2 xs
  have targetMatches : D B Γ (bit (targetMatch U) xs) := by
    apply compositionValue equalityTest ![instanceAt U,nextCode] (suc z)
      xs ![suc r,suc r] (equalitySelf (suc r))
    intro i
    exact Fin.cases userRun (Fin.cases next (fun k => Fin.elim0 k)) i
  have leaf : D B Γ (bit (literalBetaLeaf V U) xs) := by
    unfold literalBetaLeaf
    exact conjunctionAccept _ _ xs (onTape V 0 (suc z) xs valid)
      (conjunctionAccept _ _ xs (onTape V 2 (suc z) xs resultValid)
        (conjunctionAccept _ _ xs sourceTest
          (conjunctionAccept _ _ xs functionTest
            (conjunctionAccept _ _ xs agreement targetMatches))))
  have payload : D B Γ (unary (nodeGood (literal 1 6) 0) (suc z) p) :=
    (packedNode (literal 1 6) (numeral 6) [] (literalGraph 6 ![p])).1
  have checked : D B Γ (bit (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 6 0) xs) := by
    unfold NumberedWindowInternalLiteralRootDispatchNumericProof.guard
    apply compositionValue (nodeGood (literal 1 6) 0) ![.projection 1]
      (suc z) xs ![p] payload
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  simp only [withBetaLeaf]
  exact conjunctionAccept (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 6 0) (literalBetaLeaf V U) xs checked leaf

#print axioms exact_CanonicalRawInstance
#print axioms exact_CanonicalBetaLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafProofV1
