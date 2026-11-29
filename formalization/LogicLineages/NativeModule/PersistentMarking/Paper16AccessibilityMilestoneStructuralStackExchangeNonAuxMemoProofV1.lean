module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextUpdateProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Introduce the positive original nonauxiliary bit into the exact shared raw memo. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport compositionValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter rawSource rawTarget)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualRow contextualTable exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedContextUpdateProof (contextUpdate exact_OpenContextMemoUpdate)
open NumberedWindowInternalLiteralBiAuxRawMemoStageProof (rawAuxMemoGate rawAuxMemoStage)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo exact_OpenBiAuxRawMemoSelected)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixStageKeys)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixPreviousTable)
open Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionProofV1 (exact_OpenNonAuxRawMemoProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fallbackAtTable (X : Program 2) (V : Program 1) (q r prior old : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm q r)))
    (table : D B Γ (contextualTable (rawAuxMemoStage X V) old z prior))
    (noAux : D B Γ (unary termShape z q))
    (original : D B Γ (programGraph X (suc z) ![q,r])) :
    D B Γ (programGraph (biAuxRawMemo X V) (suc z) ![q,r]) := by
  let R := rawAuxMemoStage X V
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  obtain ⟨source,target⟩ := exact_MatrixStageKeys B α Γ prior old z q r key
  let shape := unaryAfter termShape rawSource
  let rest := conjunction (unaryAfter V rawSource)
    (conjunction (unaryAfter V rawTarget) (typedMemoStage (constantOne 4)))
  have rejected : D B Γ (programGraph shape z xs) :=
    unaryGraph termShape rawSource z q xs noAux source
  have gate : D B Γ (programGraph (rawAuxMemoGate V) z xs) := rejectLeft shape rest xs rejected
  have fallback : D B Γ (programGraph (binaryAfter X rawSource rawTarget) (suc z) xs) := by
    apply compositionValue X ![rawSource,rawTarget] (suc z) xs ![q,r] original
    intro i
    exact Fin.cases source (Fin.cases target (fun j => Fin.elim0 j)) i
  have update : D B Γ (contextUpdate R (suc z) z prior old) :=
    zeroBranchIntro (rawAuxMemoGate V) (binaryAfter X rawSource rawTarget) (constantOne 4)
      (suc z) xs gate fallback
  have row := (exact_OpenContextMemoUpdate R (suc z) z prior old table).mp update
  have selected : D B Γ (contextualRow R (suc z) z (pairTerm q r)) :=
    headTransport (scratchRow (constantZero 2) R) (suc z)
      (suc prior) (pairTerm q r) ![z,z] key row
  exact (exact_OpenBiAuxRawMemoSelected X V q r).mpr
    ((exact_OpenSelectedContextMemo R (suc z) z q r).mpr selected)

theorem exact_OpenNonAuxRawMemoEquivalence : OpenNonAuxRawMemoEquivalence := by
  intro X V B α Γ q r positive noAux
  refine ⟨exact_OpenNonAuxRawMemoProjection X V B α Γ q r positive noAux, ?_⟩
  intro direct
  let R := rawAuxMemoStage X V
  let goal := programGraph (biAuxRawMemo X V) (suc z) ![q,r]
  apply exact_MatrixPreviousTable R B α Γ z q r z goal positive
  intro β j Δ prior old keep key table
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  have rejected := renameInto noAux j Δ keep
  simp only [unaryRename,zRelabel] at rejected
  have held := renameInto direct j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at held
  simp only [zRelabel] at table
  exact fallbackAtTable X V (q.relabel j) (r.relabel j) prior old key table rejected held

#print axioms exact_OpenNonAuxRawMemoEquivalence

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoProofV1
