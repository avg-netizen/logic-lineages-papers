module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Rebuild and select the physical cell at the same successor rank.
Frozen target SHA-256 `ccb32e22060542a74fcda0621d4184aabc3fa84ae96492f479892b5d02454dd5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (binaryGraph)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankStep)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankSelectedRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem project (Base : Program 2) (head tail : Program 4) (useHead : Bool)
    (prior old a t : OTerm α) :
    let R := binaryAfter fieldCons head tail
    G B Γ (scratchTable Base R) old ![prior,z,z] →
    G B Γ head a ![prior,old,z,z] →
    G B Γ tail t ![prior,old,z,z] →
    G B Γ (applyUnary (rowColumn useHead) (selectedRawRow Base R))
      (if useHead then a else t) ![suc prior] := by
  intro R table left right
  let row := rawCons a t
  let q := suc prior
  let tape : Fin 4 → OTerm α := ![prior,old,z,z]
  have update : G B Γ R row tape :=
    binaryGraph fieldCons head tail row a t tape (consGraph a t) left right
  have selected := (exact_RawRankSelectedRow Base R B α Γ q row).mpr
    ((exact_RawRankStep Base R B α Γ prior old row table).mp update)
  obtain ⟨read⟩ := canonicalCell (body := B) (Γ := Γ) a t
  cases useHead
  · exact makeUnary cellTail (selectedRawRow Base R) t q row ⟨.conjunctionRight (.conjunctionRight read)⟩ selected
  · exact makeUnary cellHead (selectedRawRow Base R) a q row ⟨.conjunctionLeft (.conjunctionRight read)⟩ selected

theorem exact_OpenRawRankBuild : OpenRawRankBuild := by
  intro Base head tail useHead B α Γ prior value R calculate
  let goal := programGraph (applyUnary (rowColumn useHead) (selectedRawRow Base R)) value ![suc prior]
  change Nonempty (Derivation B Γ goal)
  apply programCases (scratchTable Base R) ![prior,z,z] goal
  intro β j Δ old keep table
  simp only [tripleInputsRename,zRelabel] at table
  have desired := calculate β j Δ old keep table
  have reflected : Nonempty (Derivation B Δ
      (programGraph (applyUnary (rowColumn useHead) (selectedRawRow Base R)) (value.relabel j)
        ![suc (prior.relabel j)])) := by
    let k := prior.relabel j
    let v := value.relabel j
    cases useHead
    · apply programCases head ![k,old,z,z] _
      intro γ m Ξ a stay other
      simp only [goal,programRename,oneRename,sucRelabel]
      simp only [quadInputsRename,zRelabel] at other
      have tab := renameInto table m Ξ stay
      have want := renameInto desired m Ξ stay
      simp only [programRename,tripleInputsRename,zRelabel,k] at tab
      simp only [stageColumn,Bool.false_eq_true,if_false,programRename,quadInputsRename,zRelabel] at want
      exact project Base head tail false (k.relabel m) (old.relabel m) a (v.relabel m) tab other want
    · apply programCases tail ![k,old,z,z] _
      intro γ m Ξ t stay other
      simp only [goal,programRename,oneRename,sucRelabel]
      simp only [quadInputsRename,zRelabel] at other
      have tab := renameInto table m Ξ stay
      have want := renameInto desired m Ξ stay
      simp only [programRename,tripleInputsRename,zRelabel,k] at tab
      simp only [stageColumn,if_pos rfl,programRename,quadInputsRename,zRelabel] at want
      exact project Base head tail true (k.relabel m) (old.relabel m) (v.relabel m) t tab want other
  simpa only [goal,programRename,oneRename,sucRelabel] using reflected

#print axioms exact_OpenRawRankBuild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1
