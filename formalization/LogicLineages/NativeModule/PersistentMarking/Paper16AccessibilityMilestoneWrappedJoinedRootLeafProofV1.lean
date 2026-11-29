module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawGuardOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicTickNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxFallbackDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDualTypedRawProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen targets SHA-256 `49db2ea95ddae356f8dd4218355f85c4789e36edd3c3924196cfd676bd5c4eb7`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw freeTest bottomTest)
open NumberedWindowInternalLiteralAtomicRawGuardOpenProof (exact_OpenLiteralAtomicRawUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot atomicFallback rootBottomComparison)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux auxiliaryFallback)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralDualTypedRawProof (exact_OpenDualTypedRawEndpoints)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit exact_OpenLiteralRootCaseElimination)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (readNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody Reports)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawRunRootProof (rootRunRecover)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headTest)
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem eraseGuard {n : Nat} (test accepted : Program n) (xs : Fin n → OTerm α)
    (held : D B Γ (programGraph (branch test accepted (constantZero n)) (suc z) xs)) :
    D B Γ (programGraph accepted (suc z) xs) := by
  apply optionGraphCases test xs _
  · intro β j Δ keep no
    let tape := fun k => (xs k).relabel j
    rw [programRename,sucRelabel,zRelabel]
    have h := renameInto held j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at h
    exact zeroBranchElim test accepted (constantZero n) (suc z) tape no h
  · intro β j Δ pred keep yes
    let tape := fun k => (xs k).relabel j
    have h := renameInto held j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at h
    have zero := successorBranchElim test accepted (constantZero n) (suc z) pred tape yes h
    obtain ⟨bad⟩ := valueUnique (constantZero n) (suc z) z tape zero (constantZeroValue tape)
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

private theorem atomicRootUnderlying (P : Program 3) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (atomicRoot P) xs)) :
    D B Γ (bit P xs) := by
  let F := onRaw freeTest 0
  let T := onRaw bottomTest 0
  let ordinary := branch T P (constantZero 3)
  let free := conjunction P rootBottomComparison
  change D B Γ (programGraph P (suc z) xs)
  apply optionGraphCases F xs _
  · intro β j Δ keep rejects
    let tape := fun i => (xs i).relabel j
    rw [programRename,sucRelabel,zRelabel]
    have h := renameInto held j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at h
    exact eraseGuard T P tape (zeroBranchElim F ordinary free (suc z) tape rejects h)
  · intro β j Δ pred keep accepts
    let tape := fun i => (xs i).relabel j
    rw [programRename,sucRelabel,zRelabel]
    have h := renameInto held j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at h
    obtain ⟨fields⟩ := conjunctionRecover P rootBottomComparison tape
      (successorBranchElim F ordinary free (suc z) pred tape accepts h)
    exact ⟨Derivation.conjunctionLeft fields⟩

theorem exact_OpenRootWitnessEquation : OpenRootWitnessEquation := by
  intro B α Γ q w r payload shape read
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have header : D B Γ (unary (nodeGood (literal 1 0) 1) (suc z) w) := by
    apply compositionRecover (nodeGood (literal 1 0) 1) (fun _ : Fin 1 => .projection 1)
      (suc z) xs ![w] shape
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  have readField : D B Γ (unary (field 0) payload w) := by
    apply compositionRecover (field 0) (fun _ : Fin 1 => .projection 1) payload xs ![w] read
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  have fields : Reports B Γ w cellTail [payload] := ⟨readField,trivial⟩
  exact readNode (literal 1 0) w (numeral 0) [payload] (literalGraph 0 ![w]) header fields

private theorem literalRootSelect (leaf : Nat → Program 3) (q r : OTerm α)
    (tag : Nat) (fields : List (OTerm α))
    (held : D B Γ (bit (root leaf) ![q,rawCons (numeral tag) (packedBody fields),r])) :
    D B Γ (bit (leaf tag) ![q,rawCons (numeral tag) (packedBody fields),r]) := by
  let payload := rawCons (numeral tag) (packedBody fields)
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  apply exact_OpenLiteralRootCaseElimination leaf xs _ held
  intro picked arity _ Δ _ guardRun selected
  by_cases same : tag = picked
  · subst picked
    exact selected
  · have rejects : D B Δ (programGraph (guard picked arity) z xs) := by
      apply compositionValue (nodeGood (literal 1 picked) arity) ![.projection 1]
        z xs ![payload] (exact_OpenLiteralOtherTag picked tag arity fields same)
      intro i
      obtain rfl := Fin.eq_zero i
      exact projectionValue 1 xs
    obtain ⟨bad⟩ := valueUnique (guard picked arity) (suc z) z xs guardRun rejects
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

theorem exact_OpenStrictDualSelectedRootLeaf : OpenStrictDualSelectedRootLeaf := by
  intro C s leaf other rawBase base rawT V T B α Γ ctx ty q w r tag fields payload low cert held
  let raw := strictDualRaw C s leaf other rawBase base rawT V T
  let P := root (leafAtAuxiliary leaf)
  let F := fallback other
  let R := atomicRoot P
  let O := auxiliaryFallback (atomicFallback F)
  let A := coveredMemoWindow C s rawBase rawT V
  let Z := strictSealedWindow C s base T
  let actual := rootWitnessTerm payload
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let ys : Fin 5 → OTerm α := ![ctx,ty,q,actual,r]
  have asRoot := inputsTransport (guardedRaw raw) (suc z) xs ys
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩
      (Fin.cases cert (Fin.cases ⟨refl _⟩ (fun j => Fin.elim0 j))))) i) held
  have original := exact_OpenLiteralAtomicRawUnderlying raw ys asRoot
  obtain ⟨reports⟩ := exact_OpenDualTypedRawEndpoints P F A Z V ctx ty q actual r original
  obtain ⟨types⟩ := exact_OpenTypedRaw5 B R O A V α Γ ctx ty q actual r
  have opened := Derivation.implicationElimination (Derivation.conjunctionLeft types)
    (Derivation.conjunctionLeft reports)
  have run : D B Γ (programGraph (NumberedWindowInternalSparseRawRun.ownRun R O) (suc z) ![q,actual,r]) :=
    ⟨.conjunctionRight (.conjunctionLeft opened)⟩
  have atomRoot := rootRunRecover R O q payload r run
  have routed := atomicRootUnderlying P ![q,payload,r] atomRoot
  have raised := literalRootSelect (leafAtAuxiliary leaf) q r tag fields routed
  have checked : D B Γ (programGraph (branch sourceIsAux (leaf tag) (constantZero 3)) (suc z) ![q,payload,r]) :=
    by simpa only [bit,leafAtAuxiliary,if_pos low] using raised
  exact eraseGuard sourceIsAux (leaf tag) ![q,payload,r] checked

theorem exact_OpenHeadFrontUnderlying : OpenHeadFrontUnderlying := by
  intro leaf tag B α Γ xs low held
  have stage : D B Γ (programGraph
      (branch (headTest 1) (branch (headTest 2) (leaf tag) (constantZero 3)) (constantZero 3))
      (suc z) xs) := by simpa only [bit,headFrontLeaf,if_pos low] using held
  exact eraseGuard (headTest 2) (leaf tag) xs
    (eraseGuard (headTest 1) (branch (headTest 2) (leaf tag) (constantZero 3)) xs stage)

#print axioms exact_OpenRootWitnessEquation
#print axioms exact_OpenStrictDualSelectedRootLeaf
#print axioms exact_OpenHeadFrontUnderlying

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
