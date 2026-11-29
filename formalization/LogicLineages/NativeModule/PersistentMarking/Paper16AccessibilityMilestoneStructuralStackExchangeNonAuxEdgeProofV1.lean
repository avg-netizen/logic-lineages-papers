module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedAuxEdgeIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextUpdateProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Install both actual nonauxiliary typed memo rows by their original zero branch. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalLiteralTypedAuxEdgeIntroProof (exact_OpenTypedAuxEdgeNonAux)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualRow contextualTable exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedContextUpdateProof (exact_OpenContextMemoUpdate)
open NumberedWindowInternalLiteralTypedDualMemoProof (memoBit exact_OpenDualContextMemo)
open NumberedWindowInternalLiteralTypedMemoStageProof
  (typedMemoStage stageGuard carrierTerm childOnCarrier exact_OpenTypedMemoStage)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (memoBitRename)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixPreviousTable)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rowAt (Base : Program 4) (ctx q r prior old : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm q r)))
    (table : D B Γ (contextualTable (typedMemoStage Base) old ctx prior))
    (ordinary : D B Γ (unary termShape z q)) :
    D B Γ (memoBit (typedMemoStage Base) ctx q r) := by
  let R := typedMemoStage Base
  let c := carrierTerm ctx old prior
  have base : D B Γ (acceptEdge (constantOne 4) c z q r) := oneConstantValue ![c,z,q,r]
  have gate : D B Γ (acceptEdge (stageGuard Base) c z q r) :=
    exact_OpenTypedAuxEdgeNonAux (constantOne 4) (childOnCarrier Base) c z q r base ordinary
  have update := (exact_OpenTypedMemoStage Base ctx old prior q r key).mpr gate
  have row := (exact_OpenContextMemoUpdate R (suc z) ctx prior old table).mp update
  have ready : D B Γ (contextualRow R (suc z) ctx (pairTerm q r)) :=
    headTransport (scratchRow (constantZero 2) R) (suc z) (suc prior) (pairTerm q r) ![ctx,z] key row
  exact (exact_OpenSelectedContextMemo R (suc z) ctx q r).mpr ready

private theorem ordered (Base : Program 4) (ctx q r : OTerm α)
    (positive : D B Γ (ltF z (pairTerm q r))) (ordinary : D B Γ (unary termShape z q)) :
    D B Γ (memoBit (typedMemoStage Base) ctx q r) := by
  apply exact_MatrixPreviousTable (typedMemoStage Base) B α Γ ctx q r z _ positive
  intro β j Δ prev old keep key tab
  rw [memoBitRename]
  have h := renameInto ordinary j Δ keep
  simp only [unaryRename,zRelabel] at h
  exact rowAt Base (ctx.relabel j) (q.relabel j) (r.relabel j) prev old key tab h

theorem exact_OpenNonAuxMemoBaseEquivalence : OpenNonAuxMemoBaseEquivalence := by
  intro Base B α Γ ctx ty q r positive reversePositive source target
  let R := typedMemoStage Base
  constructor
  · intro edge
    exact ((exact_OpenDualContextMemo Base R ctx ty q r).mp edge).1
  · intro base
    have left := ordered Base ctx q r positive source
    have right := ordered Base ctx r q reversePositive target
    exact (exact_OpenDualContextMemo Base R ctx ty q r).mpr ⟨base,left,right⟩

#print axioms exact_OpenNonAuxMemoBaseEquivalence

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeProofV1
