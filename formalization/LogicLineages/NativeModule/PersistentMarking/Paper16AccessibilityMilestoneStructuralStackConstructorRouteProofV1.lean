module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! Only the matching physical header selects a constructor branch.
Frozen target SHA-256 `3238f0764bd2f5a0cc1d93b60e80ba3a3a1e61bf718520b064450b3deb8fc537`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (rawConstructorRows)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem offArm (test arity actual : Nat) (fields : List (OTerm α)) (left right : Program 4)
    (out : OTerm α) (tape : Fin 4 → OTerm α) (different : actual ≠ test)
    (key : G B Γ currentKey (rawCons (numeral actual) (packedBody fields)) tape) :
    (G B Γ (branch (unaryAfter (header test arity) currentKey) left right) out tape ↔
      G B Γ left out tape) := by
  let raw := rawCons (numeral actual) (packedBody fields)
  let ctrl := unaryAfter (header test arity) currentKey
  have no : G B Γ (header test arity) z ![raw] :=
    exact_OpenLiteralOtherTag test actual arity fields different
  have testRun : G B Γ ctrl z tape := unaryGraph (header test arity) currentKey z raw tape no key
  exact ⟨zeroBranchElim ctrl left right out tape testRun, zeroBranchIntro ctrl left right out tape testRun⟩

private theorem selectedArm (tag arity : Nat) (fields : List (OTerm α)) (left right : Program 4)
    (out : OTerm α) (tape : Fin 4 → OTerm α) (length : fields.length = arity)
    (key : G B Γ currentKey (rawCons (numeral tag) (packedBody fields)) tape) :
    (G B Γ (branch (unaryAfter (header tag arity) currentKey) left right) out tape ↔
      G B Γ right out tape) := by
  let raw := rawCons (numeral tag) (packedBody fields)
  let L := literal 1 tag
  have expected : G B Γ L (numeral tag) ![raw] := literalGraph tag ![raw]
  have hit : G B Γ (header tag arity) (suc z) ![raw] := by
    change G B Γ (nodeGood L arity) (suc z) ![raw]
    rw [← length]
    exact (packedNode L (numeral tag) fields expected).1
  let ctrl := unaryAfter (header tag arity) currentKey
  have test : G B Γ ctrl (suc z) tape := unaryGraph (header tag arity) currentKey (suc z) raw tape hit key
  exact ⟨successorBranchElim ctrl left right out z tape test,
    successorBranchIntro ctrl left right out z tape test⟩

theorem exact_RawConstructorRoute : RawConstructorRoute := by
  intro fallback arms tag B α Γ prior old out fields tape arity key
  obtain ⟨n,hn⟩ := tag
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · let left : Program 4 := branch (unaryAfter (header 1 2) currentKey) (branch (unaryAfter (header 2 2) currentKey) (branch (unaryAfter (header 3 1) currentKey) (branch (unaryAfter (header 4 2) currentKey) (branch (unaryAfter (header 5 5) currentKey) (branch (unaryAfter (header 6 4) currentKey) (fallback) (arms 6)) (arms 5)) (arms 4)) (arms 3)) (arms 2)) (arms 1)
    exact selectedArm 0 2 fields left (arms 0) out tape arity key
  · let left : Program 4 := branch (unaryAfter (header 2 2) currentKey) (branch (unaryAfter (header 3 1) currentKey) (branch (unaryAfter (header 4 2) currentKey) (branch (unaryAfter (header 5 5) currentKey) (branch (unaryAfter (header 6 4) currentKey) (fallback) (arms 6)) (arms 5)) (arms 4)) (arms 3)) (arms 2)
    exact (offArm 0 2 1 fields _ (arms 0) out tape (by decide) key).trans
      (selectedArm 1 2 fields left (arms 1) out tape arity key)
  · let left : Program 4 := branch (unaryAfter (header 3 1) currentKey) (branch (unaryAfter (header 4 2) currentKey) (branch (unaryAfter (header 5 5) currentKey) (branch (unaryAfter (header 6 4) currentKey) (fallback) (arms 6)) (arms 5)) (arms 4)) (arms 3)
    exact (offArm 0 2 2 fields _ (arms 0) out tape (by decide) key).trans
      ((  offArm 1 2 2 fields _ (arms 1) out tape (by decide) key).trans
      (selectedArm 2 2 fields left (arms 2) out tape arity key))
  · let left : Program 4 := branch (unaryAfter (header 4 2) currentKey) (branch (unaryAfter (header 5 5) currentKey) (branch (unaryAfter (header 6 4) currentKey) (fallback) (arms 6)) (arms 5)) (arms 4)
    exact (offArm 0 2 3 fields _ (arms 0) out tape (by decide) key).trans
      ((  offArm 1 2 3 fields _ (arms 1) out tape (by decide) key).trans
      ((  offArm 2 2 3 fields _ (arms 2) out tape (by decide) key).trans
      (selectedArm 3 1 fields left (arms 3) out tape arity key)))
  · let left : Program 4 := branch (unaryAfter (header 5 5) currentKey) (branch (unaryAfter (header 6 4) currentKey) (fallback) (arms 6)) (arms 5)
    exact (offArm 0 2 4 fields _ (arms 0) out tape (by decide) key).trans
      ((  offArm 1 2 4 fields _ (arms 1) out tape (by decide) key).trans
      ((  offArm 2 2 4 fields _ (arms 2) out tape (by decide) key).trans
      ((  offArm 3 1 4 fields _ (arms 3) out tape (by decide) key).trans
      (selectedArm 4 2 fields left (arms 4) out tape arity key))))
  · let left : Program 4 := branch (unaryAfter (header 6 4) currentKey) (fallback) (arms 6)
    exact (offArm 0 2 5 fields _ (arms 0) out tape (by decide) key).trans
      ((  offArm 1 2 5 fields _ (arms 1) out tape (by decide) key).trans
      ((  offArm 2 2 5 fields _ (arms 2) out tape (by decide) key).trans
      ((  offArm 3 1 5 fields _ (arms 3) out tape (by decide) key).trans
      ((  offArm 4 2 5 fields _ (arms 4) out tape (by decide) key).trans
      (selectedArm 5 5 fields left (arms 5) out tape arity key)))))
  · let left := fallback
    exact (offArm 0 2 6 fields _ (arms 0) out tape (by decide) key).trans
      ((  offArm 1 2 6 fields _ (arms 1) out tape (by decide) key).trans
      ((  offArm 2 2 6 fields _ (arms 2) out tape (by decide) key).trans
      ((  offArm 3 1 6 fields _ (arms 3) out tape (by decide) key).trans
      ((  offArm 4 2 6 fields _ (arms 4) out tape (by decide) key).trans
      ((  offArm 5 5 6 fields _ (arms 5) out tape (by decide) key).trans
      (selectedArm 6 4 fields left (arms 6) out tape arity key))))))

  · omega

#print axioms exact_RawConstructorRoute

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1
