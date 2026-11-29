module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomOnEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumeralEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! All six physical observer reports on matching active nonauxiliary tags.
Frozen target SHA-256 `8ec6c9af05a8f37e07a8cef3602da9038795321bc73d8681d4d2f6803e0ae320`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedNonAuxObserversProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestEvaluationProof (exactEqualityEvaluation)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalNumeralEvaluationProof (actualOriginalNumeralEvaluation)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest)
open NumberedWindowInternalLiteralAtomOnEdgeProof
  (atomicStamp atomObserver exact_OpenAtomStampZero exact_OpenAtomObserverIntro)
open NumberedWindowInternalLiteralAuxProfileLeastProof (functionHead)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (maskedCoordinate unaryObserver exact_OpenUnaryObserverIntro)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem differentNumerals (a b : Nat) (ne : a ≠ b) :
    G B Γ equalityTest z ![numeral a,numeral b] := by
  let xs := a ::ᵥ b ::ᵥ nil
  have row := actualOriginalNumeralEvaluation B 2 equalityTest xs α
  have args : (fun i : Fin 2 => (numeral (xs.get i) : OTerm α)) = ![numeral a,numeral b] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  rw [args,exactEqualityEvaluation a b,if_neg ne] at row
  simp only [G,programGraph]
  exact row.map (fun d => weakenClosed d Γ)

private theorem tagReport (tag : Nat) (fs : List (OTerm α)) :
    D B Γ (unary cellHead (numeral tag) (packedEndpoint tag fs)) := by
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral tag) (packedBody fs)
  exact ⟨.conjunctionLeft (.conjunctionRight cell)⟩

private theorem plainReport (tag : Nat) (fs : List (OTerm α)) (notAux : tag ≠ 6) :
    D B Γ (unary termShape z (packedEndpoint tag fs)) :=
  nodeTagReject 6 4 (numeral tag) fs (differentNumerals tag 6 notAux)

private theorem atomReport (tag : Nat) (fs : List (OTerm α)) (notFree : tag ≠ 0) (notBottom : tag ≠ 3) :
    D B Γ (unary atomicStamp z (packedEndpoint tag fs)) := by
  let raw := packedEndpoint tag fs
  have f : D B Γ (unary freeTest z raw) :=
    nodeTagReject 0 2 (numeral tag) fs (differentNumerals tag 0 notFree)
  have b : D B Γ (unary bottomTest z raw) :=
    nodeTagReject 3 1 (numeral tag) fs (differentNumerals tag 3 notBottom)
  have absent : D B Γ (unary atomicTest z raw) :=
    zeroBranchIntro freeTest bottomTest (literal 1 1) z ![raw] f b
  exact exact_OpenAtomStampZero raw absent

private theorem maskedZero (p : Program 1) (q : OTerm α)
    (plain : D B Γ (unary termShape z q)) : D B Γ (unary (maskedCoordinate p) z q) :=
  zeroBranchIntro termShape (constantZero 1) p z ![q] plain (zeroConstantValue ![q])

theorem exact_OpenPackedNonAuxObserverReports : OpenPackedNonAuxObserverReports := by
  intro tag B α Γ ctx ty fs gs active
  have allowed : tag ≠ 0 ∧ tag ≠ 3 ∧ tag ≠ 6 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl | rfl | rfl <;> decide
  let a := packedEndpoint tag fs
  let b := packedEndpoint tag gs
  have aq := plainReport (B := B) (Γ := Γ) tag fs allowed.2.2
  have bq := plainReport (B := B) (Γ := Γ) tag gs allowed.2.2
  have bothUnary (p : Program 1) (value : OTerm α)
      (av : D B Γ (unary p value a)) (bv : D B Γ (unary p value b)) :
      ∃ v, D B Γ (NumberedWindowInternalLiteralRoundObserverTargets.observe (unaryObserver p) ctx ty a v) ∧
        D B Γ (NumberedWindowInternalLiteralRoundObserverTargets.observe (unaryObserver p) ctx ty b v) :=
    ⟨value, exact_OpenUnaryObserverIntro p ctx ty a value av,
      exact_OpenUnaryObserverIntro p ctx ty b value bv⟩
  have masked (p : Program 1) := bothUnary (maskedCoordinate p) z (maskedZero p a aq) (maskedZero p b bq)
  intro O member
  simp only [childGuardObservers,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bothUnary cellHead (numeral tag) (tagReport tag fs) (tagReport tag gs)
  · exact ⟨z, exact_OpenAtomObserverIntro ctx ty a z (atomReport tag fs allowed.1 allowed.2.1),
      exact_OpenAtomObserverIntro ctx ty b z (atomReport tag gs allowed.1 allowed.2.1)⟩
  · exact bothUnary termShape z aq bq
  · exact masked (field 0)
  · exact masked (field 1)
  · exact masked functionHead

#print axioms exact_OpenPackedNonAuxObserverReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedNonAuxObserversProofV1
