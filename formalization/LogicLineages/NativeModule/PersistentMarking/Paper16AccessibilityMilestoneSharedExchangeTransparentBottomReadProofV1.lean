module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomMatrixProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks

/-! Frozen target SHA-256 `d835e499ac6e09da846c18acbbe13aaa54f03852995d8d16e7956d740e0e8e63`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal compareNumbers)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront bottomLeaf bottomDifferent bottomOutput)
open Paper16AccessibilityMilestoneSharedExchangeFreeBottomMatrixProofV1 (exact_OpenFreeMatrixBottomReflection)
open Paper16AccessibilityMilestoneSharedExchangeTransparentBottomTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem right (p q : Program 3) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (conjunction p q) xs)) : D B Γ (bit q xs) :=
  (conjunctionRecover p q xs held).map Derivation.conjunctionRight

theorem exact_OpenBottomLeafDistinct : OpenBottomLeafDistinct := by
  intro V Ann old B α Γ q payload r held
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let emits : Program 3 := .composition compareNumbers ![.projection 2,bottomOutput Ann]
  let test : Program 3 := .composition compareNumbers ![.projection 0,.projection 2]
  let t := conjunction bottomDifferent emits
  have active : D B Γ (bit (bottomLeaf V Ann) xs) := held
  have a := right (guard 7 0) (conjunction (onRaw V 0) (conjunction (onRaw V 2) t)) xs active
  have b := right (onRaw V 0) (conjunction (onRaw V 2) t) xs a
  have c := right (onRaw V 2) t xs b
  have differ : D B Γ (bit bottomDifferent xs) :=
    (conjunctionRecover bottomDifferent emits xs c).map Derivation.conjunctionLeft
  let assumed := eqn q r
  let Δ := assumed :: Γ
  have same : D B Δ (eqn q r) := ⟨.hypothesis List.mem_cons_self⟩
  have compares : G B Δ test (suc z) xs := by
    change G B Δ (.composition compareNumbers ![.projection 0,.projection 2]) (suc z) xs
    rw [exact_DispatchControlAST.2.2.2.1]
    apply compositionValue equalityTest ![.projection 0,.projection 2] (suc z) xs ![q,r]
      (equalityOfEqual q r same)
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)) i
  have bad := successorBranchElim test (literal 3 1) (constantZero 3) (suc z) z xs
    compares (withHyp differ assumed)
  exact (valueUnique (constantZero 3) (suc z) z xs bad (constantZeroValue xs)).map
    (fun impossible => Derivation.implicationIntroduction (sucNeZeroApply impossible))

theorem exact_OpenFreeMatrixImageDistinctFromBottom : OpenFreeMatrixImageDistinctFromBottom := by
  intro F Decl TV HV B α Γ dom name depth raw image ty arg inserted valid matrix distinct
  let assumed := eqn image (bottomTerm ty)
  let Δ := assumed :: Γ
  have same : D B Δ (eqn image (bottomTerm ty)) := ⟨.hypothesis List.mem_cons_self⟩
  have before := exact_OpenFreeMatrixBottomReflection F Decl TV HV B α Δ dom name depth raw image ty
    (withHyp inserted assumed) (withHyp valid assumed) (withHyp matrix assumed) same
  obtain ⟨a⟩ := before
  obtain ⟨b⟩ := withHyp distinct assumed
  exact ⟨.implicationIntroduction (.implicationElimination b a)⟩

#print axioms exact_OpenBottomLeafDistinct
#print axioms exact_OpenFreeMatrixImageDistinctFromBottom

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomReadProofV1
