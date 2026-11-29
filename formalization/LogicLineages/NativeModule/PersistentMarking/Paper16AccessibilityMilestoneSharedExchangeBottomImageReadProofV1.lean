module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomReadProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Frozen target SHA-256 `375bebe33895a96c64ed2b6f9e3ff908d17f59e3a5ba372f49dfff2dd0962f73`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal zeroAt compareNumbers)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary targetBottom)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront bottomLeaf bottomDifferent bottomOutput)
open Paper16AccessibilityMilestoneSharedExchangeBottomImageTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentBottomReadProofV1 (exact_OpenBottomLeafDistinct)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (targetBottomShape)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem eraseAux (leaf : Nat → Program 3) (xs : Fin 3 → OTerm α)
    (h : D B Γ (bit (leafAtAuxiliary leaf 7) xs)) : D B Γ (bit (leaf 7) xs) := by
  let test := conjunction (leaf 7) targetBottom
  let p := branch sourceIsAux (leaf 7) test
  change G B Γ p (suc z) xs at h
  apply optionGraphCases sourceIsAux xs
  · intro β j Δ keep no
    simp only [bit,programRename,sucRelabel,zRelabel]
    have held := renameInto h j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at held
    exact zeroBranchElim sourceIsAux (leaf 7) test (suc z) (fun i => (xs i).relabel j) no held
  · intro β j Δ k keep yes
    simp only [bit,programRename,sucRelabel,zRelabel]
    have held := renameInto h j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at held
    have selected := successorBranchElim sourceIsAux (leaf 7) test (suc z) k
      (fun i => (xs i).relabel j) yes held
    exact (conjunctionRecover (leaf 7) targetBottom _ selected).map Derivation.conjunctionLeft

private theorem right (p q : Program 3) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (conjunction p q) xs)) : D B Γ (bit q xs) :=
  (conjunctionRecover p q xs held).map Derivation.conjunctionRight

private theorem bottomTarget (V Ann : Program 1) (q payload r ty : OTerm α)
    (ann : D B Γ (unary Ann ty q)) (bare : D B Γ (bit (bottomLeaf V Ann) ![q,payload,r])) :
    D B Γ (eqn r (bottomTerm ty)) := by
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let emitted := bottomTerm ty
  let compares : Program 3 := .composition compareNumbers ![.projection 2,bottomOutput Ann]
  let last := conjunction bottomDifferent compares
  have a := right (guard 7 0) (conjunction (onRaw V 0) (conjunction (onRaw V 2) last)) xs bare
  have b := right (onRaw V 0) (conjunction (onRaw V 2) last) xs a
  have c := right (onRaw V 2) last xs b
  have compare := right bottomDifferent compares xs c
  have code := onTape Ann 0 ty xs ann
  have packed := consOfGraph (onRaw Ann 0) (zeroAt 3) ty z xs code (literalGraph 0 xs)
  have output : G B Γ (bottomOutput Ann) emitted xs :=
    consOfGraph (literal 3 3) (consOf (onRaw Ann 0) (zeroAt 3)) (numeral 3) (rawCons ty z)
      xs (literalGraph 3 xs) packed
  change G B Γ (.composition compareNumbers ![.projection 2,bottomOutput Ann]) (suc z) xs at compare
  rw [exact_DispatchControlAST.2.2.2.1] at compare
  apply equalityOfAcceptance
  apply compositionRecover equalityTest ![.projection 2,bottomOutput Ann] (suc z) xs ![r,emitted] compare
  intro i
  exact Fin.cases (projectionValue 2 xs) (Fin.cases output (fun k => Fin.elim0 k)) i

theorem exact_OpenWrappedBottomLeafRead : OpenWrappedBottomLeafRead := by
  intro V Ann U origin leaves atSeven B α Γ q payload r ty leaf annotation held
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have opened : D B Γ (bit (conjunction (leafAtAuxiliary leaves 7) targetBottomShape) xs) :=
    eraseAux leaf xs held
  have again := (conjunctionRecover (leafAtAuxiliary leaves 7) targetBottomShape xs opened).map
    Derivation.conjunctionLeft
  have bare := eraseAux leaves xs again
  rw [atSeven] at bare
  have same := bottomTarget V Ann q payload r ty annotation bare
  have apart := exact_OpenBottomLeafDistinct V Ann origin B α Γ q payload r bare
  refine ⟨same,?_⟩
  let equality := eqn q (bottomTerm ty)
  obtain ⟨different⟩ := withHyp apart equality
  obtain ⟨retained⟩ := withHyp same equality
  exact ⟨.implicationIntroduction (.implicationElimination different
    (ID1Completion.InternalTagArithmeticSupportProof.trans (.hypothesis List.mem_cons_self) (symm retained)))⟩

#print axioms exact_OpenWrappedBottomLeafRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageReadProofV1
