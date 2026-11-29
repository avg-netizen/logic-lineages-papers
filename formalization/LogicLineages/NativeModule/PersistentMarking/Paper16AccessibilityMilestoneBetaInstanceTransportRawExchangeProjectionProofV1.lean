module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionTargetsV1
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

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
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
open NumberedWindowInternalLiteralTypedDualMemoProof (memoBit)
open NumberedWindowInternalLiteralBiAuxRawMemoStageProof (rawAuxMemoGate rawAuxMemoStage)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo exact_OpenBiAuxRawMemoSelected)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixStageKeys)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixPreviousTable)
open Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem originalAtTable (X : Program 2) (V : Program 1) (q r prior old : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm q r)))
    (table : D B Γ (contextualTable (rawAuxMemoStage X V) old z prior))
    (noAux : D B Γ (unary termShape z q))
    (memo : D B Γ (programGraph (biAuxRawMemo X V) (suc z) ![q,r])) :
    D B Γ (programGraph X (suc z) ![q,r]) := by
  let R := rawAuxMemoStage X V
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  have selected := (exact_OpenBiAuxRawMemoSelected X V q r).mp memo
  have current : D B Γ (contextualRow R (suc z) z (pairTerm q r)) :=
    (exact_OpenSelectedContextMemo R (suc z) z q r).mp selected
  have atSuccessor : D B Γ (contextualRow R (suc z) z (suc prior)) :=
    headTransport (scratchRow (constantZero 2) R) (suc z)
      (pairTerm q r) (suc prior) ![z,z] (key.map symm) current
  have computed := (exact_OpenContextMemoUpdate R (suc z) z prior old table).mpr atSuccessor
  obtain ⟨source,target⟩ := exact_MatrixStageKeys B α Γ prior old z q r key
  let shape := unaryAfter termShape rawSource
  let rest := conjunction (unaryAfter V rawSource)
    (conjunction (unaryAfter V rawTarget) (typedMemoStage (constantOne 4)))
  have rejected : D B Γ (programGraph shape z xs) :=
    unaryGraph termShape rawSource z q xs noAux source
  have gate : D B Γ (programGraph (rawAuxMemoGate V) z xs) := rejectLeft shape rest xs rejected
  have fallback := zeroBranchElim (rawAuxMemoGate V) (binaryAfter X rawSource rawTarget) (constantOne 4)
    (suc z) xs gate computed
  apply compositionRecover X ![rawSource,rawTarget] (suc z) xs ![q,r] fallback
  intro i
  exact Fin.cases source (Fin.cases target (fun j => Fin.elim0 j)) i

theorem exact_OpenNonAuxRawMemoProjection : OpenNonAuxRawMemoProjection := by
  intro X V B α Γ q r positive noAux memo
  let R := rawAuxMemoStage X V
  let goal := programGraph X (suc z) ![q,r]
  apply exact_MatrixPreviousTable R B α Γ z q r z goal positive
  intro β j Δ prior old keep key table
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  have rejected := renameInto noAux j Δ keep
  simp only [unaryRename,zRelabel] at rejected
  have held := renameInto memo j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at held
  simp only [zRelabel] at table
  exact originalAtTable X V (q.relabel j) (r.relabel j) prior old key table rejected held

#print axioms exact_OpenNonAuxRawMemoProjection

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionProofV1
