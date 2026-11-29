module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Exact accepted-row inversion through original totality and functionality.
Frozen target SHA-256 `263cce6f604f8eb229ee601d2c7149deb69bd1b488b9a41ea9a062618398d596`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1 (stageColumn rowColumn)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankStep)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankSelectedRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankReadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem identifyColumn (Base : Program 2) (head tail : Program 4) (useHead : Bool)
    (prior old row actual a b : OTerm α) :
    let R := binaryAfter fieldCons head tail
    let pick := applyUnary (rowColumn useHead) (selectedRawRow Base R)
    let tape : Fin 4 → OTerm α := ![prior,old,z,z]
    G B Γ (scratchTable Base R) old ![prior,z,z] →
    G B Γ R row tape →
    G B Γ fieldCons row ![a,b] →
    G B Γ head a tape →
    G B Γ tail b tape →
    G B Γ pick actual ![suc prior] →
    G B Γ (stageColumn useHead head tail) actual tape := by
  intro R pick tape table update pair left right report
  let packed := rawCons a b
  let q := suc prior
  have atStep := (exact_RawRankStep Base R B α Γ prior old row table).mp update
  have packedAt : G B Γ (scratchRow Base R) packed ![q,z,z] :=
    outputTransport (scratchRow Base R) row packed ![q,z,z] (consEquation row a b pair) atStep
  have selected := (exact_RawRankSelectedRow Base R B α Γ q packed).mpr packedAt
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) a b
  cases useHead
  · have col := makeUnary cellTail (selectedRawRow Base R) b q packed
      ⟨.conjunctionRight (.conjunctionRight cell)⟩ selected
    have eq := valueUnique pick b actual ![q] col report
    exact outputTransport tail b actual tape eq right
  · have col := makeUnary cellHead (selectedRawRow Base R) a q packed
      ⟨.conjunctionLeft (.conjunctionRight cell)⟩ selected
    have eq := valueUnique pick a actual ![q] col report
    exact outputTransport head a actual tape eq left

private theorem rowAtTape (Base : Program 2) (head tail : Program 4) (useHead : Bool)
    (prior old actual : OTerm α) :
    let R := binaryAfter fieldCons head tail
    let read := applyUnary (rowColumn useHead) (selectedRawRow Base R)
    let tape : Fin 4 → OTerm α := ![prior,old,z,z]
    G B Γ (scratchTable Base R) old ![prior,z,z] →
    G B Γ read actual ![suc prior] →
    G B Γ (stageColumn useHead head tail) actual tape := by
  intro R read tape table report
  let goal := programGraph (stageColumn useHead head tail) actual tape
  change Nonempty (Derivation B Γ goal)
  apply programCases R tape goal
  intro β j Δ row keep hRow
  simp only [tape,quadInputsRename,zRelabel] at hRow
  let xs : Fin 4 → OTerm β := ![prior.relabel j,old.relabel j,z,z]
  apply programCompositionCases fieldCons ![head,tail] row xs (goal.relabel j) hRow
  intro γ k values Ξ stay packed parts
  have moved := keepsComp Γ Δ Ξ j k keep stay
  let m := k ∘ j
  let cur := prior.relabel m
  let prev := old.relabel m
  let dest := actual.relabel m
  have tab := renameInto table m Ξ moved
  have out := renameInto report m Ξ moved
  have stage := renameInto hRow k Ξ stay
  simp only [programRename,tripleInputsRename,zRelabel] at tab
  simp only [programRename,oneRename,sucRelabel] at out
  simp only [programRename,quadInputsRename,zRelabel,Term.relabel_relabel] at stage
  have firstProj : ((![head,tail] : Fin 2 → Program 4) 0) = head := rfl
  have secondProj : ((![head,tail] : Fin 2 → Program 4) 1) = tail := rfl
  have h : G B Ξ head (values 0) ![cur,prev,z,z] := by
    simpa only [xs,quadInputsRename,zRelabel,Term.relabel_relabel,m,cur,prev,firstProj] using parts 0
  have t : G B Ξ tail (values 1) ![cur,prev,z,z] := by
    simpa only [xs,quadInputsRename,zRelabel,Term.relabel_relabel,m,cur,prev,secondProj] using parts 1
  have pair : G B Ξ fieldCons (row.relabel k) ![values 0,values 1] := by
    have same : values = ![values 0,values 1] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i
    simpa only [← same] using packed
  simp only [goal,tape,programRename,quadInputsRename,zRelabel,Term.relabel_relabel]
  exact identifyColumn Base head tail useHead cur prev (row.relabel k) dest (values 0)
    (values 1) tab stage pair h t out

theorem exact_OpenRawRankRead : OpenRawRankRead := by
  intro Base head tail useHead B α Γ prior value goal R held use
  apply programCases (scratchTable Base R) ![prior,z,z] goal
  intro β j Δ old keep table
  simp only [tripleInputsRename,zRelabel] at table
  have observe := renameInto held j Δ keep
  simp only [programRename,oneRename,sucRelabel] at observe
  exact use β j Δ old keep table
    (rowAtTape Base head tail useHead (prior.relabel j) old (value.relabel j) table observe)

#print axioms exact_OpenRawRankRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadProofV1
