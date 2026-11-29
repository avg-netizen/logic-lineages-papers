module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIrreflexivity)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess rejectOfNotLess)
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalArithmeticProgramsSupportProof (additionValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof (exact_OpenSingletonRetain)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundType boundIndex boundBeforeDepth)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenBoundRead)
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (readBoundComparison)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem notBefore (i cutoff : OTerm α)
    (weak : D B Γ (ltF cutoff (suc i))) : D B Γ (ltF i cutoff).not := by
  let assumed := ltF i cutoff
  have recent : D B (assumed :: Γ) (ltF i cutoff) :=
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  have inherited : D B (assumed :: Γ) (ltF cutoff (suc i)) := weak.map (fun h => addHyp h assumed)
  obtain ⟨cycle⟩ := strictWeakTrans i cutoff i recent inherited
  obtain ⟨absurd⟩ := actualOriginalOrderIrreflexivity B α i
  exact ⟨Derivation.implicationIntroduction
    (Derivation.implicationElimination (weakenClosed absurd (assumed :: Γ)) cycle)⟩

private theorem emitShifted (amount cutoff ty index : OTerm α) :
    D B Γ (programGraph shiftedMatrixReport
      (suc (namedTerm 1 ty (OrdinaryArithmetic.addTerm index amount)))
      ![amount,cutoff,namedTerm 1 ty index]) := by
  let raw := namedTerm 1 ty index
  let xs : Fin 3 → OTerm α := ![amount,cutoff,raw]
  let out := OrdinaryArithmetic.addTerm index amount
  have fields := exact_OpenBoundRead (B := B) (Γ := Γ) ty index
  have tyRead : D B Γ (programGraph boundType ty xs) :=
    onTape (field 0) 2 ty xs fields.2.1
  have indexRead : D B Γ (programGraph boundIndex index xs) :=
    onTape (field 1) 2 index xs fields.2.2
  have increased : D B Γ (programGraph shiftedMatrixIndex out xs) := by
    apply compositionValue addition ![boundIndex,.projection 0] out xs ![index,amount]
      (additionValue index amount)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact indexRead
    · obtain rfl := Fin.eq_zero j
      exact projectionValue 0 xs
  have tail := consOfGraph shiftedMatrixIndex (constantZero 3) out z xs increased
    (constantZeroValue xs)
  have body := consOfGraph boundType (consOf shiftedMatrixIndex (constantZero 3))
    ty (rawCons out z) xs tyRead tail
  have emitted : D B Γ (programGraph shiftedMatrixNode (namedTerm 1 ty out) xs) :=
    consOfGraph (literal 3 1) (consOf boundType (consOf shiftedMatrixIndex (constantZero 3)))
      (numeral 1) (rawCons ty (rawCons out z)) xs (literalGraph 1 xs) body
  apply compositionValue .succ (fun _ : Fin 1 => shiftedMatrixNode) (suc (namedTerm 1 ty out)) xs
    ![namedTerm 1 ty out] (successorValue ![namedTerm 1 ty out])
  intro i
  obtain rfl := Fin.eq_zero i
  exact emitted

/-- The comparison and both branch graphs are witnessed in the original
open arithmetic calculus on the literal bound code. -/
theorem exact_OpenMatrixShiftBound : OpenMatrixShiftBound := by
  intro B α Γ amount cutoff ty index
  let raw := namedTerm 1 ty index
  let xs : Fin 3 → OTerm α := ![amount,cutoff,raw]
  constructor
  · intro early
    have yes : D B Γ (programGraph boundBeforeDepth (suc z) xs) :=
      readBoundComparison ltTest amount cutoff ty index (suc z) (acceptOfLess index cutoff early)
    exact successorBranchIntro boundBeforeDepth shiftedMatrixReport retainSingleton (suc raw) z xs
      yes (exact_OpenSingletonRetain amount cutoff raw)
  · intro weak
    have no : D B Γ (programGraph boundBeforeDepth z xs) :=
      readBoundComparison ltTest amount cutoff ty index z
        (rejectOfNotLess index cutoff (notBefore index cutoff weak))
    exact zeroBranchIntro boundBeforeDepth shiftedMatrixReport retainSingleton
      (suc (namedTerm 1 ty (OrdinaryArithmetic.addTerm index amount))) xs no
      (emitShifted amount cutoff ty index)

#print axioms exact_OpenMatrixShiftBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
