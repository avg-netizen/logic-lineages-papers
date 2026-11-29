module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Exact zero-depth compatibility of the simultaneous matrix callback.
Frozen target SHA-256 `2b22c86d97de8d1ef00789ba2c74a9d9060ec0533c0e8c4e6401aca49417f2be`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue successorValue projectionValue programRename valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed cursorBoundSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem selectedBound (seed : Program 2) (e ty idx q : OTerm α) :
    G B Γ (cursorSeed seed) q ![e,boundTerm ty idx] ↔
    G B Γ cursorBoundSeed q ![e,boundTerm ty idx] := by
  let key := boundTerm ty idx
  let xs : Fin 2 → OTerm α := ![e,key]
  have tag : G B Γ (seedInput boundShape 1) (suc z) xs := by
    apply compositionValue boundShape (fun _ : Fin 1 => .projection 1) (suc z) xs ![key]
      (exact_OpenBoundRead (B := B) (Γ := Γ) ty idx).1
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  exact ⟨successorBranchElim (seedInput boundShape 1) seed cursorBoundSeed q z xs tag,
    successorBranchIntro (seedInput boundShape 1) seed cursorBoundSeed q z xs tag⟩

private def wire : Program 3 := .composition cursorBoundSeed ![.projection 0,.projection 2]

private theorem wireValue (a b c result : OTerm α) :
    G B Γ wire result ![a,b,c] ↔ G B Γ cursorBoundSeed result ![a,c] := by
  let xs : Fin 3 → OTerm α := ![a,b,c]
  let p : Fin 2 → Program 3 := ![.projection 0,.projection 2]
  have recs (i : Fin 2) : G B Γ (p i) ((![a,c] : Fin 2 → OTerm α) i) xs :=
    Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 2 xs) (fun j => Fin.elim0 j)) i
  exact ⟨fun h => compositionRecover cursorBoundSeed p result xs ![a,c] h recs,
    fun h => compositionValue cursorBoundSeed p result xs ![a,c] h recs⟩

theorem exact_StackMatrixBoundAtZero : StackMatrixBoundAtZero := by
  intro H seed B α Γ e ty idx q
  let key := boundTerm ty idx
  let xs : Fin 3 → OTerm α := ![e,z,key]
  have control : G B Γ (.projection 1) z xs := projectionValue 1 xs
  constructor
  · intro held
    have output := zeroBranchElim (.projection 1) stackBoundZero (matrixBoundAtDepth H) (suc q) xs control held
    apply (selectedBound seed e ty idx q).mpr
    apply programCases wire xs (programGraph cursorBoundSeed q ![e,key])
    intro β j Δ value keep seen
    simp only [xs,tripleInputsRename,zRelabel] at seen
    let x' : Fin 3 → OTerm β := ![e.relabel j,z,key.relabel j]
    let q' := q.relabel j
    have picked := renameInto output j Δ keep
    simp only [programRename,xs,tripleInputsRename,sucRelabel,zRelabel] at picked
    have got := compositionRecover .succ (fun _ : Fin 1 => wire) (suc q') x' ![value] picked
      (fun i => by
        obtain rfl := Fin.eq_zero i
        exact seen)
    have eq := (valueUnique .succ (suc value) (suc q') ![value] (successorValue ![value]) got).map cancelSuc
    have base := (wireValue (e.relabel j) z (key.relabel j) value).mp seen
    simp only [programRename,binaryInputsRename]
    exact outputTransport cursorBoundSeed value q' ![e.relabel j,key.relabel j] eq base
  · intro held
    have base := (wireValue e z key q).mpr ((selectedBound seed e ty idx q).mp held)
    have result : G B Γ stackBoundZero (suc q) xs := by
      apply compositionValue .succ (fun _ : Fin 1 => wire) (suc q) xs ![q] (successorValue ![q])
      intro i
      obtain rfl := Fin.eq_zero i
      exact base
    exact zeroBranchIntro (.projection 1) stackBoundZero (matrixBoundAtDepth H) (suc q) xs control result

#print axioms exact_StackMatrixBoundAtZero

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundProofV2
