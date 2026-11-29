module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof

/-! The actual matrix takes the checked cursor result at both depth branches.
Frozen target SHA-256 `538790eb24c693ac07c8fb27bfd9a01b1e8c25498ac6bfca23d241041694798f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (leftZero)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalEqualityTestSubtractionProof (actualOriginalSubtractionDiagonal)
open ID1Completion.InternalEqualityTestSubtractionSupportProof (subTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (rejectOfNotLess)
open ID1Completion.InternalNumericIteration (repeatGraph repeatProgram)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIrreflexivity)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans orderRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorProofV1
  (exact_MatrixBoundZeroExhausted exact_MatrixBoundZeroHit)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2
  (exact_MatrixSlotCursor exact_MatrixSlotExhausted exact_MatrixSlotHit)
open Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (x : Formula α) :=
  Nonempty (Derivation B Γ x)

private theorem repeatRetape (entries state index count : OTerm α)
    (same : D B Γ (eqn index count)) (h : D B Γ (repeatGraph cursorStep state count (rawCons entries z))) :
    D B Γ (repeatGraph cursorStep state index (rawCons entries z)) := by
  let initial := rawCons entries z
  exact inputsTransport (repeatProgram cursorStep) state ![count,initial] ![index,initial]
    (fun i => Fin.cases (same.map symm) (Fin.cases ⟨refl initial⟩ (fun j => Fin.elim0 j)) i) h

private theorem actualGap (depth index count : OTerm α)
    (equal : D B Γ (eqn index (OrdinaryArithmetic.addTerm depth count))) :
    G B Γ subtract count ![depth,index] :=
  subTransport count depth (OrdinaryArithmetic.addTerm depth count) depth index
    ⟨refl depth⟩ (equal.map symm)
    ((actualOriginalSubtractionDiagonal B α depth count).map (fun d => weakenClosed d Γ))

private theorem outsideBit (depth index count : OTerm α)
    (equal : D B Γ (eqn index (OrdinaryArithmetic.addTerm depth count))) :
    G B Γ ltTest z ![index,depth] := by
  let p := ltF index depth
  apply rejectOfNotLess index depth
  apply Nonempty.map Derivation.implicationIntroduction
  let Δ := p :: Γ
  obtain ⟨e⟩ := equal.map (Derivation.weakening (fun r hr => List.mem_cons_of_mem p hr))
  have weak : D B Δ (ltF depth (suc (OrdinaryArithmetic.addTerm depth count))) := leftWeakAdd depth count
  obtain ⟨strict⟩ := strictWeakTrans index depth (OrdinaryArithmetic.addTerm depth count)
    ⟨.hypothesis List.mem_cons_self⟩ weak
  obtain ⟨irrefl⟩ := actualOriginalOrderIrreflexivity B α index
  exact ⟨Derivation.implicationElimination (weakenClosed irrefl Δ) (orderRight index (symm e) strict)⟩

theorem exact_BoundExhaustedRun : BoundExhaustedRun := by
  intro H positive B α Γ entries pred ty index count excess depth result equal run
  cases positive
  · have indexEq : D B Γ (eqn index count) := equal.map (fun h => trans h (leftZero count))
    exact exact_MatrixBoundZeroExhausted H B α Γ entries ty index excess (repeatRetape entries _ index count indexEq run)
  · let state := rawCons z excess
    have actual := (exact_MatrixSlotCursor B α Γ entries (suc pred) ty index count state
      (actualGap (suc pred) index count equal)).mpr run
    exact (exact_MatrixSlotExhausted H B α Γ entries pred ty index excess
      (suc (boundTerm ty result)) (outsideBit (suc pred) index count equal) actual).mpr ⟨refl _⟩

theorem exact_BoundHitRun : BoundHitRun := by
  intro H positive B α Γ entries pred ty index count addr rest raw image depth equal run read moved atZero
  cases positive
  · have indexEq : D B Γ (eqn index count) := equal.map (fun h => trans h (leftZero count))
    have output := exact_MatrixBoundZeroHit H B α Γ entries ty index ty addr rest raw
      (repeatRetape entries _ index count indexEq run) read
    exact outputTransport (stackMatrixBound H) (suc raw) (suc image) ![entries,z,boundTerm ty index]
      ((atZero ⟨refl z⟩).map congSuc) output
  · let state := rawCons (rawCons (rawCons ty addr) rest) z
    have actual := (exact_MatrixSlotCursor B α Γ entries (suc pred) ty index count state
      (actualGap (suc pred) index count equal)).mpr run
    exact (exact_MatrixSlotHit H B α Γ entries pred ty index ty addr rest z raw (suc image)
      (outsideBit (suc pred) index count equal) actual read).mpr moved

#print axioms exact_BoundExhaustedRun
#print axioms exact_BoundHitRun

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsProofV1
