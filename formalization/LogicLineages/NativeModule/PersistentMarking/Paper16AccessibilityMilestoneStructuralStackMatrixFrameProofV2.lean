module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Actual addressed frame access to the shared recursive matrix.
Frozen target SHA-256 `0a07b69e9c673f63e8e093fd76a65221f2f7a958efaac8b529595731e5e3456e`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue programRename valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorProofV1 (exact_CursorSeedOther)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem zeroTape (H : Program 2) (entries source out : OTerm α) :
    G B Γ (stackMatrixFrameSeed H) out ![entries,source] ↔
    G B Γ (stackMatrixRaw H) out ![entries,z,source] := by
  let xs : Fin 2 → OTerm α := ![entries,source]
  let ys : Fin 3 → OTerm α := ![entries,z,source]
  let ops : Fin 3 → Program 2 := ![.projection 0,constantZero 2,.projection 1]
  have known (i : Fin 3) : G B Γ (ops i) (ys i) xs :=
    Fin.cases (projectionValue 0 xs)
      (Fin.cases (constantZeroValue xs) (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j))) i
  exact ⟨fun h => compositionRecover (stackMatrixRaw H) ops out xs ys h known,
    fun h => compositionValue (stackMatrixRaw H) ops out xs ys h known⟩

private theorem toSuccess (H : Program 2) (xs : Fin 3 → OTerm α) (value : OTerm α)
    (h : G B Γ (stackMatrixRaw H) value xs) :
    G B Γ (stackMatrixSeed H) (suc value) xs := by
  apply compositionValue .succ (fun _ : Fin 1 => stackMatrixRaw H) (suc value) xs ![value]
    (successorValue ![value])
  intro i
  obtain rfl := Fin.eq_zero i
  exact h

theorem exact_StackMatrixFrameRaw : StackMatrixFrameRaw := by
  intro H B α Γ entries source out
  constructor
  · intro h
    exact toSuccess H ![entries,z,source] out ((zeroTape H entries source out).mp h)
  · intro h
    let xs : Fin 3 → OTerm α := ![entries,z,source]
    apply programCases (stackMatrixRaw H) xs (programGraph (stackMatrixFrameSeed H) out ![entries,source])
    intro β j Δ value keep known
    simp only [xs,tripleInputsRename,zRelabel] at known
    let ys : Fin 3 → OTerm β := ![entries.relabel j,z,source.relabel j]
    have moved := renameInto h j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel,sucRelabel] at moved
    have expected := toSuccess H ys value known
    have same := (valueUnique (stackMatrixSeed H) (suc value) (suc (out.relabel j)) ys expected moved).map cancelSuc
    rw [programRename,binaryInputsRename]
    exact (zeroTape H (entries.relabel j) (source.relabel j) (out.relabel j)).mpr
      (outputTransport (stackMatrixRaw H) value (out.relabel j) ys same known)

theorem exact_StackMatrixFrameNonbound : StackMatrixFrameNonbound := by
  intro H B α Γ e key q no
  exact (exact_CursorSeedOther (stackMatrixFrameSeed H) B α Γ e key q no).trans
    (exact_StackMatrixFrameRaw H B α Γ e key q)

#print axioms exact_StackMatrixFrameRaw
#print axioms exact_StackMatrixFrameNonbound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2

