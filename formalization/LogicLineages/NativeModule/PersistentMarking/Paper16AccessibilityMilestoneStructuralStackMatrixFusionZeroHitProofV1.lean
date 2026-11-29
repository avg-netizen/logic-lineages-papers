module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionOlderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Join the raw zero shift identity to the physically unshifted cursor.
Frozen target SHA-256 `d67d845270b16f54b8f6af47675964815c58484fa127b7e13e6ea5ac42c779aa`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalEqualityTestSubtractionSupportProof (subTransport)
open ID1Completion.InternalEqualityTestSubtractionProof (actualOriginalSubtractionAbsorption)
open ID1Completion.InternalLessThanSupportProof (rejectOfZeroDifference)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2 (exact_StackMatrixBoundAtZero)
open Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorProofV1 (exact_MatrixPushCursorAgreement)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotOpenProofV2 (exact_MatrixSlotHit)
open Paper16AccessibilityMilestoneStructuralStackMatrixFusionOlderProofV1 (exact_MatrixCursorAtZero)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledCancellationProofV1 (exact_OpenInstalledShiftCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1 (exact_OpenUnitZeroShift)
open Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem seedField (p : Program 1) (i : Fin 2) (out : OTerm α)
    (xs : Fin 2 → OTerm α) (given : Nonempty (Derivation B Γ (unary p out (xs i)))) :
    G B Γ (seedInput p i) out xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] given
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

theorem exact_CursorSeedAtFoundEntry : CursorSeedAtFoundEntry := by
  intro seed B α Γ env ty index storedTy address tail extra raw report found
  let entry := rawCons storedTy address
  let rest := rawCons entry tail
  let state := rawCons rest extra
  let xs : Fin 2 → OTerm α := ![env,boundTerm ty index]
  let ys : Fin 2 → OTerm α := ![state,ty]
  obtain ⟨cursor⟩ := canonicalCell (body := B) (Γ := Γ) rest extra
  obtain ⟨top⟩ := canonicalCell (body := B) (Γ := Γ) entry tail
  obtain ⟨paired⟩ := canonicalCell (body := B) (Γ := Γ) storedTy address
  have remaining : Nonempty (Derivation B Γ (unary cellHead rest state)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cursor)⟩
  have decoded : Nonempty (Derivation B Γ (unary boundArgumentAddress address rest)) :=
    makeUnary cellTail cellHead address rest entry
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight paired)⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight top)⟩
  have rawRead := makeUnary rawLeast boundArgumentAddress raw rest address report decoded
  have atState := makeUnary (applyUnary rawLeast boundArgumentAddress) cellHead raw state rest rawRead remaining
  have emit : G B Γ emitBoundCursor raw ys :=
    successorBranchIntro (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm raw _ ys
      (seedField cellHead 0 rest ys remaining) (seedField _ 0 raw ys atState)
  obtain ⟨atTag,atType,_⟩ := exact_OpenBoundRead (B := B) (Γ := Γ) ty index
  have finish : G B Γ cursorBoundSeed raw xs := by
    apply compositionValue emitBoundCursor ![stackCursor,seedInput (field 0) 1] raw xs ys emit
    intro i
    exact Fin.cases found (Fin.cases (seedField (field 0) 1 ty xs atType) (fun j => Fin.elim0 j)) i
  exact successorBranchIntro (seedInput boundShape 1) seed cursorBoundSeed raw z xs
    (seedField boundShape 1 (suc z) xs atTag) finish

theorem exact_MatrixFusionOlderZeroHit : MatrixFusionOlderZeroHit := by
  intro V TV headers B α Γ old entry arg ty index gap storedTy address tail extra raw raised
    Va H remaining atIndex oldCursor report valid high
  let env := rawCons entry old
  let state := rawCons remaining extra
  let seed : Program 2 := .projection 1
  let idx := OrdinaryArithmetic.addTerm (suc z) gap
  have absorbed : G B Γ subtract z ![idx,suc z] :=
    (actualOriginalSubtractionAbsorption B α (suc z) gap).map (fun h => weakenClosed h Γ)
  have no := rejectOfZeroDifference index (suc z)
    (subTransport z idx (suc z) index (suc z) (atIndex.map symm) ⟨refl _⟩ absorbed)
  have before := (exact_MatrixSlotHit H B α Γ old z ty index storedTy address tail extra raw
    (suc raised) no oldCursor report).mpr high
  have sameState := (exact_MatrixPushCursorAgreement B α Γ entry old z ty index gap state atIndex).mp oldCursor
  have exactCursor := (exact_MatrixCursorAtZero B α Γ env ty index state).mp sameState
  have direct := exact_CursorSeedAtFoundEntry seed B α Γ env ty index storedTy address tail extra raw report exactCursor
  have after := (exact_StackMatrixBoundAtZero H seed B α Γ env ty index raw).mpr direct
  have zero := exact_OpenUnitZeroShift V TV B α Γ raw valid
  have middle := exact_OpenInstalledShiftCancellation Va headers B α Γ raw arg z raised raw valid high zero
  exact ⟨exact_MatrixValueAtBound (stackMatrixBound H) B α Γ old (suc z) ty index raised before,
    exact_MatrixValueAtBound (stackMatrixBound H) B α Γ env z ty index raw after,middle⟩

#print axioms exact_CursorSeedAtFoundEntry
#print axioms exact_MatrixFusionOlderZeroHit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitProofV1
