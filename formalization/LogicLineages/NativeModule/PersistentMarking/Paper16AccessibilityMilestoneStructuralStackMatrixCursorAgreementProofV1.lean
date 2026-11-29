module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Preserve the exact matrix at a literal bound cell and at every other raw code.
Frozen target SHA-256 `05f15b3efa404d51d909ecfcc1f25bf4f60616af08445c6d96425f3d17de2041`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp formulaCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (exactBody applyUnary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2 (exact_StackMatrixBoundAtZero)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2 (exact_StackMatrixFrameNonbound)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem boundCursor (H : Program 2) (entries ty index out : OTerm α)
    (held : G B Γ (cursorSeed (stackMatrixFrameSeed H)) out ![entries,boundTerm ty index]) :
    G B Γ (stackMatrixSeed H) (suc out) ![entries,z,boundTerm ty index] := by
  have atBound := (exact_StackMatrixBoundAtZero H (stackMatrixFrameSeed H) B α Γ entries ty index out).mpr held
  exact exact_MatrixValueAtBound (stackMatrixBound H) B α Γ entries z ty index out atBound

theorem exact_MatrixCursorAtLiteralBound : MatrixCursorAtLiteralBound := by
  intro H B α Γ entries ty index out
  let C := cursorSeed (stackMatrixFrameSeed H)
  let M := stackMatrixSeed H
  let raw := boundTerm ty index
  constructor
  · exact boundCursor H entries ty index out
  · intro accepted
    apply programCases C ![entries,raw] _
    intro β j Δ computed keep cursor
    simp only [raw,binaryInputsRename,boundTermRename] at cursor
    simp only [raw,programRename,binaryInputsRename,boundTermRename]
    let e := entries.relabel j
    let r := boundTerm (ty.relabel j) (index.relabel j)
    have known := renameInto accepted j Δ keep
    simp only [raw,programRename,tripleInputsRename,zRelabel,sucRelabel,boundTermRename] at known
    have actual := boundCursor H e (ty.relabel j) (index.relabel j) computed cursor
    have eq := (valueUnique M (suc computed) (suc (out.relabel j)) ![e,z,r] actual known).map cancelSuc
    exact outputTransport C computed (out.relabel j) ![e,r] eq cursor

private theorem rawTape2 (p : Program 2) (out e raw other : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn raw other)))
    (held : G B Γ p out ![e,raw]) :
    G B Γ p out ![e,other] :=
  inputsTransport p out ![e,raw] ![e,other] (fun i =>
    Fin.cases ⟨refl e⟩ (Fin.cases same (fun k => Fin.elim0 k)) i) held

private theorem rawTape3 (p : Program 3) (out e raw other : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn raw other)))
    (held : G B Γ p out ![e,z,raw]) :
    G B Γ p out ![e,z,other] :=
  inputsTransport p out ![e,z,raw] ![e,z,other] (fun i =>
    Fin.cases ⟨refl e⟩ (Fin.cases ⟨refl z⟩ (Fin.cases same (fun k => Fin.elim0 k))) i) held

private theorem openAtRaw (raw : OTerm α) (goal : Formula α)
    (named : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ty index : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (raw.relabel j) (boundTerm ty index))) →
      Nonempty (Derivation B Δ (goal.relabel j)))
    (other : G B ((headerAt 1 2 raw).not :: Γ) boundShape z ![raw] →
      Nonempty (Derivation B ((headerAt 1 2 raw).not :: Γ) goal)) :
    Nonempty (Derivation B Γ goal) := by
  let f := headerAt 1 2 raw
  apply formulaCases f
  · apply exact_OpenCoverHeaderFields 1 2 B α (f :: Γ) raw goal
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ fields keep len read packed
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,more⟩⟩⟩
    all_goals try simp at len
    exact named β j Δ ty index (fun p hp => keep p (List.mem_cons_of_mem _ hp)) packed
  · let test := conjunction
      (.composition ID1Completion.InternalEqualityTest.equalityTest ![cellHead,literal 1 1])
      (applyUnary (exactBody 2) cellTail)
    apply other
    exact conjunctionReject cellGood test ![raw] ⟨Derivation.hypothesis List.mem_cons_self⟩

theorem exact_MatrixCursorAgreement : MatrixCursorAgreement := by
  intro H B α Γ entries raw out
  let C := cursorSeed (stackMatrixFrameSeed H)
  let M := stackMatrixSeed H
  constructor
  · intro run
    apply openAtRaw raw (programGraph M (suc out) ![entries,z,raw])
    · intro β j Δ ty index keep same
      have held := renameInto run j Δ keep
      simp only [programRename,binaryInputsRename] at held
      simp only [programRename,tripleInputsRename,sucRelabel,zRelabel]
      let e := entries.relabel j
      let n := raw.relabel j
      let q := boundTerm ty index
      have stepped := (exact_MatrixCursorAtLiteralBound H B β Δ e ty index (out.relabel j)).mp
        (rawTape2 C (out.relabel j) e n q same held)
      exact rawTape3 M (suc (out.relabel j)) e q n (same.map symm) stepped
    · intro off
      exact (exact_StackMatrixFrameNonbound H B α _ entries raw out
        (by simpa only [NumberedWindowInternalSparsePathEnvelopeTargets.unary] using off)).mp
        (withHyp run _)
  · intro run
    apply openAtRaw raw (programGraph C out ![entries,raw])
    · intro β j Δ ty index keep same
      have held := renameInto run j Δ keep
      simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at held
      simp only [programRename,binaryInputsRename]
      let e := entries.relabel j
      let n := raw.relabel j
      let q := boundTerm ty index
      have stepped := (exact_MatrixCursorAtLiteralBound H B β Δ e ty index (out.relabel j)).mpr
        (rawTape3 M (suc (out.relabel j)) e n q same held)
      exact rawTape2 C (out.relabel j) e q n (same.map symm) stepped
    · intro off
      exact (exact_StackMatrixFrameNonbound H B α _ entries raw out
        (by simpa only [NumberedWindowInternalSparsePathEnvelopeTargets.unary] using off)).mpr
        (withHyp run _)

#print axioms exact_MatrixCursorAtLiteralBound
#print axioms exact_MatrixCursorAgreement

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementProofV1
