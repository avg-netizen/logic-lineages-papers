module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextUpdateProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue successorValue headTransport zeroSuccessorCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm addSucc sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralTypedContextMemoProof
  (contextualRow contextualTable selectedContextMemo exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedContextUpdateProof (contextUpdate exact_OpenContextMemoUpdate)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lambdaAtStage (bound : Program 3)
    (prev old input depth bind body result args : OTerm α)
    (key : D B Γ (eqn (suc prev) (pairTerm depth (lambdaTerm bind body))))
    (table : D B Γ (contextualTable (singletonMatrixStage bound) old input prev))
    (child : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound))
      (rawCons result args) ![input,suc depth,body])) :
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) (lambdaTerm bind result)
      ![prev,old,input,z]) := by
  let raw := lambdaTerm bind body
  let tape : Fin 4 → OTerm α := ![prev,old,input,z]
  let nextDepth := unaryAfter .succ matrixDepth
  let readChild := matrixField 1
  let childResult := matrixChildTerm nextDepth readChild
  let built := lambdaTerm bind result
  let R := singletonMatrixStage bound
  obtain ⟨d,r⟩ := exact_MatrixStageKeys B α Γ prev old input depth raw key
  have live := actualLambdaLexicalShape (body := B) (Γ := Γ) bind body
  have bumped : D B Γ (programGraph nextDepth (suc depth) tape) :=
    unaryGraph .succ matrixDepth (suc depth) depth tape (successorValue ![depth]) d
  have bodyCode : D B Γ (programGraph readChild body tape) :=
    unaryGraph (field 1) matrixRaw body raw tape live.childRead r
  have binder : D B Γ (programGraph (matrixField 0) bind tape) :=
    unaryGraph (field 0) matrixRaw bind raw tape live.domainRead r
  obtain ⟨strict⟩ := (exact_OpenSingletonMatrixRank B α Γ).2 depth bind body
  obtain ⟨sameKey⟩ := key
  have earlier : D B Γ (ltF (pairTerm (suc depth) body) (suc prev)) :=
    ⟨orderRight (pairTerm (suc depth) body) (symm sameKey) strict⟩
  have row := (exact_MatrixEarlierLookup R nextDepth readChild B α Γ prev old input (suc depth)
    body (rawCons result args) table earlier bumped bodyCode).mpr child
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) result args
  have term : D B Γ (programGraph childResult result tape) :=
    unaryGraph cellHead (matrixChildRow nextDepth readChild) result (rawCons result args) tape
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight pair)⟩ row
  let fields := consOf (matrixField 0) (consOf childResult (constantZero 4))
  have rest := consOfGraph childResult (constantZero 4) result z tape term (zeroConstantValue tape)
  have emitted := consOfGraph (matrixField 0) (consOf childResult (constantZero 4))
    bind (rawCons result z) tape binder rest
  have output : D B Γ (programGraph matrixLambda built tape) :=
    consOfGraph (literal 4 2) fields (numeral 2) (rawCons bind (rawCons result z)) tape
      (literalGraph 2 tape) emitted
  let tail : List (Nat × Nat × Program 4) :=
    [(3,1,matrixRaw),(4,2,matrixOrdinary),(5,5,matrixNumbered),(6,4,matrixAuxiliary)]
  have asLambda : D B Γ (programGraph (matrixTermProbe 2 2) (suc z) tape) :=
    unaryGraph (nodeGood (literal 1 2) 2) matrixRaw (suc z) raw tape live.lambdaYes r
  have noBound : D B Γ (programGraph (matrixTermProbe 1 2) z tape) :=
    unaryGraph (nodeGood (literal 1 1) 2) matrixRaw z raw tape live.boundZero r
  have noFree : D B Γ (programGraph (matrixTermProbe 0 2) z tape) :=
    unaryGraph (nodeGood (literal 1 0) 2) matrixRaw z raw tape live.freeZero r
  have selected : D B Γ (programGraph (matrixRoute ((2,2,matrixLambda)::tail)) built tape) :=
    successorBranchIntro (matrixTermProbe 2 2) (matrixRoute tail) matrixLambda
      built z tape asLambda output
  have pastBound : D B Γ (programGraph (matrixRoute ((1,2,matrixBound bound)::(2,2,matrixLambda)::tail))
    built tape) :=
    zeroBranchIntro (matrixTermProbe 1 2) (matrixRoute ((2,2,matrixLambda)::tail))
      (matrixBound bound) built tape noBound selected
  exact zeroBranchIntro (matrixTermProbe 0 2)
    (matrixRoute ((1,2,matrixBound bound)::(2,2,matrixLambda)::tail)) matrixRaw built tape noFree pastBound

private theorem fromPrior (bound : Program 3) (prev old input depth bind body result args : OTerm α)
    (key : D B Γ (eqn (suc prev) (pairTerm depth (lambdaTerm bind body))))
    (table : D B Γ (contextualTable (singletonMatrixStage bound) old input prev))
    (child : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound))
      (rawCons result args) ![input,suc depth,body])) :
    D B Γ (programGraph (singletonMatrixValue bound) (suc (lambdaTerm bind result))
      ![input,depth,lambdaTerm bind body]) := by
  let R := singletonMatrixStage bound
  have output := lambdaAtStage bound prev old input depth bind body result args key table child
  apply programCases matrixArgs ![prev,old,input,z] _
  intro β j Δ listValue keep argsReport
  simp only [programRename,tripleInputsRename,lambdaRename,sucRelabel]
  simp only [quadInputsRename,zRelabel] at argsReport
  let p := prev.relabel j
  let o := old.relabel j
  let a := input.relabel j
  let d := depth.relabel j
  let raw := lambdaTerm (bind.relabel j) (body.relabel j)
  let value := lambdaTerm (bind.relabel j) (result.relabel j)
  have term := renameInto output j Δ keep
  simp only [programRename,quadInputsRename,lambdaRename,zRelabel] at term
  have remembered := renameInto table j Δ keep
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at remembered
  have chosen := renameInto key j Δ keep
  simp only [eqnRelabel,sucRelabel,typedPairRename,lambdaRename] at chosen
  have update : D B Δ (contextUpdate R (rawCons value listValue) a p o) :=
    consOfGraph (matrixRoute (matrixTermCases bound)) matrixArgs value listValue ![p,o,a,z] term argsReport
  have row := (exact_OpenContextMemoUpdate R (rawCons value listValue) a p o remembered).mp update
  have parent : D B Δ (contextualRow R (rawCons value listValue) a (pairTerm d raw)) :=
    headTransport (scratchRow (constantZero 2) R) (rawCons value listValue)
      (suc p) (pairTerm d raw) ![a,z] chosen row
  exact exact_MatrixValueFromRow bound B β Δ a d raw value listValue
    ((exact_OpenSelectedContextMemo R (rawCons value listValue) a d raw).mpr parent)

private theorem noKeyBelowZero (a : OTerm α) (less : D B Γ (ltF a z)) : D B Γ ⊥ := by
  apply orderCases Γ a z ⊥ less
  intro β j Δ lag _ related
  rw [zRelabel] at related
  obtain ⟨zero⟩ := related
  exact ⟨sucNeZeroApply (trans (symm (addSucc (a.relabel j) lag)) zero)⟩

theorem exact_MatrixLambdaIntro : MatrixLambdaIntro := by
  intro bound B α Γ input depth bind body transformed childArgs R child
  let raw := lambdaTerm bind body
  let key := pairTerm depth raw
  let goal := programGraph (singletonMatrixValue bound) (suc (lambdaTerm bind transformed)) ![input,depth,raw]
  let P := eqn key z
  have earlier := (exact_OpenSingletonMatrixRank B α Γ).2 depth bind body
  apply zeroSuccessorCases Γ key goal
  · obtain ⟨strict⟩ := earlier
    have impossible : D B (P :: Γ) (ltF (pairTerm (suc depth) body) z) :=
      ⟨orderRight (pairTerm (suc depth) body) (Derivation.hypothesis List.mem_cons_self) (addHyp strict P)⟩
    exact (noKeyBelowZero (pairTerm (suc depth) body) impossible).map Derivation.explosion
  · intro β j Δ prev keep current
    simp only [key,raw,typedPairRename,lambdaRename] at current
    have sub := renameInto child j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,rawConsRename] at sub
    apply programCases (scratchTable (constantZero 2) R) ![prev,input.relabel j,z] (goal.relabel j)
    intro γ k Ω old stay table
    simp only [tripleInputsRename,zRelabel] at table
    have chosen := renameInto current k Ω stay
    simp only [eqnRelabel,typedPairRename,lambdaRename,sucRelabel] at chosen
    have nested := renameInto sub k Ω stay
    simp only [programRename,tripleInputsRename,sucRelabel,rawConsRename] at nested
    have out := fromPrior bound (prev.relabel k) old ((input.relabel j).relabel k)
      ((depth.relabel j).relabel k) ((bind.relabel j).relabel k) ((body.relabel j).relabel k)
      ((transformed.relabel j).relabel k) ((childArgs.relabel j).relabel k)
      (chosen.map symm) table nested
    simpa only [goal,raw,programRename,tripleInputsRename,sucRelabel,lambdaRename] using out

#print axioms exact_MatrixLambdaIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1
