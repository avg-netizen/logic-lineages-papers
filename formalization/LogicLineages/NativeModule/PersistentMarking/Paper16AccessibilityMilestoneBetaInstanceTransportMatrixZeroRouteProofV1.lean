module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (programRename zeroSuccessorCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixStageKeys)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
  (exact_MatrixTermFromStage exact_MatrixArgumentsFromStage)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyProofV1 (exact_MatrixZeroKeyValues)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem notOnRoute (rows : List (Nat × Nat × Program 4)) (raw : OTerm α) (tape : Fin 4 → OTerm α)
    (hasRaw : D B Γ (programGraph matrixRaw raw tape))
    (tests : ∀ tag arity atTag, (tag,arity,atTag) ∈ rows →
      D B Γ (unary (nodeGood (literal 1 tag) arity) z raw)) :
    D B Γ (programGraph (matrixRoute rows) z tape) := by
  induction rows with
  | nil => exact zeroConstantValue tape
  | cons head tail ih =>
    obtain ⟨tag,arity,P⟩ := head
    have reject := unaryGraph (nodeGood (literal 1 tag) arity) matrixRaw z raw tape
      (tests tag arity P List.mem_cons_self) hasRaw
    exact zeroBranchIntro (matrixTermProbe tag arity) (matrixRoute tail) P z tape reject
      (ih (fun n l Q mem => tests n l Q (List.mem_cons_of_mem _ mem)))

theorem exact_MatrixTermZeroRoute : MatrixTermZeroRoute := by
  intro bound B α Γ input depth raw tests
  let k := pairTerm depth raw
  let goal := programGraph (singletonMatrixValue bound) (suc z) ![input,depth,raw]
  apply zeroSuccessorCases Γ k goal
  · exact (exact_MatrixZeroKeyValues bound B α (eqn k z :: Γ) input depth raw
      ⟨Derivation.hypothesis List.mem_cons_self⟩).1
  · intro β j Δ preceding keep key
    simp only [k,typedPairRename] at key
    simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
    let input' := input.relabel j
    let depth' := depth.relabel j
    let raw' := raw.relabel j
    have above : D B Δ (ltF z (pairTerm depth' raw')) := by
      obtain ⟨equal⟩ := key
      exact (zeroBelowSuccessor preceding).map (orderRight z (symm equal))
    apply exact_MatrixTermFromStage bound B β Δ input' depth' raw' z above
    intro γ l Θ prior old stay stageKey table
    let r := raw'.relabel l
    let xs : Fin 4 → OTerm γ := ![prior,old,input'.relabel l,z]
    have found := (exact_MatrixStageKeys B γ Θ prior old (input'.relabel l) (depth'.relabel l) r stageKey).2
    simp only [zRelabel]
    apply notOnRoute (matrixTermCases bound) r xs found
    intro tag arity P mem
    have first := renameInto (tests tag arity P mem) j Δ keep
    rw [unaryRename,zRelabel] at first
    simpa only [unaryRename,zRelabel,r,raw'] using renameInto first l Θ stay

theorem exact_MatrixArgsZeroRoute : MatrixArgsZeroRoute := by
  intro bound B α Γ input depth raw rejected
  let k := pairTerm depth raw
  let goal := programGraph (matrixArgumentValue bound) z ![input,depth,raw]
  apply zeroSuccessorCases Γ k goal
  · exact (exact_MatrixZeroKeyValues bound B α (eqn k z :: Γ) input depth raw
      ⟨Derivation.hypothesis List.mem_cons_self⟩).2
  · intro β j Δ preceding keep key
    simp only [k,typedPairRename] at key
    simp only [goal,programRename,tripleInputsRename,zRelabel]
    let input' := input.relabel j
    let depth' := depth.relabel j
    let raw' := raw.relabel j
    have above : D B Δ (ltF z (pairTerm depth' raw')) := by
      obtain ⟨equal⟩ := key
      exact (zeroBelowSuccessor preceding).map (orderRight z (symm equal))
    have reject := renameInto rejected j Δ keep
    rw [unaryRename,zRelabel] at reject
    apply exact_MatrixArgumentsFromStage bound B β Δ input' depth' raw' z above
    intro γ l Θ prior old stay stageKey table
    let r := raw'.relabel l
    let xs : Fin 4 → OTerm γ := ![prior,old,input'.relabel l,z]
    have found := (exact_MatrixStageKeys B γ Θ prior old (input'.relabel l) (depth'.relabel l) r stageKey).2
    have reject' : D B Θ (unary cellGood z r) := by
      simpa only [unaryRename,zRelabel,r,raw'] using renameInto reject l Θ stay
    have inactive := unaryGraph cellGood matrixRaw z r xs reject' found
    simp only [zRelabel]
    exact zeroBranchIntro (unaryAfter cellGood matrixRaw) (constantZero 4) _ z xs inactive
      (zeroConstantValue xs)

#print axioms exact_MatrixTermZeroRoute
#print axioms exact_MatrixArgsZeroRoute

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
