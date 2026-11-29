module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextUpdateProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique headTransport zeroSuccessorCases)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm cancelSuc addSucc sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans orderRight)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralTypedContextMemoProof
  (contextualRow contextualTable selectedContextMemo exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedContextUpdateProof (contextUpdate exact_OpenContextMemoUpdate)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1 (exact_MatrixLambdaIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesTargetsV1

attribute [local irreducible] programGraph

private theorem keptThrough {α β γ : Type} {Γ : List (Formula α)}
    {Δ : List (Formula β)} {Θ : List (Formula γ)} {j : α → β} {k : β → γ}
    (first : ∀ f ∈ Γ, f.relabel j ∈ Δ) (second : ∀ f ∈ Δ, f.relabel k ∈ Θ) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
  intro f allowed
  simpa only [formulaRelabelComposition] using second _ (first f allowed)

private theorem noLower {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (a : OTerm α) (less : D B Γ (ltF a z)) : D B Γ ⊥ := by
  apply orderCases Γ a z ⊥ less
  intro β j Δ lag _ related
  rw [zRelabel] at related
  obtain ⟨equalZero⟩ := related
  exact ⟨sucNeZeroApply (trans (symm (addSucc (a.relabel j) lag)) equalZero)⟩

theorem exact_MatrixPreviousTable : MatrixPreviousTable := by
  intro R B α Γ input depth raw lower goal positive use
  let key := pairTerm depth raw
  apply zeroSuccessorCases Γ key goal
  · let P := eqn key z
    obtain ⟨earlier⟩ := positive
    have impossible : D B (P :: Γ) (ltF lower z) :=
      ⟨orderRight lower (Derivation.hypothesis List.mem_cons_self) (addHyp earlier P)⟩
    exact (noLower lower impossible).map Derivation.explosion
  · intro β j Δ p keep successor
    simp only [key,typedPairRename] at successor
    apply programCases (scratchTable (constantZero 2) R) ![p,input.relabel j,z] (goal.relabel j)
    intro γ k Θ old stay table
    simp only [tripleInputsRename,zRelabel,Term.relabel_relabel] at table
    rw [formulaRelabelComposition]
    apply use γ (k ∘ j) Θ (p.relabel k) old (keptThrough keep stay) _ table
    have chosen := renameInto successor k Θ stay
    simp only [eqnRelabel,sucRelabel,typedPairRename,Term.relabel_relabel] at chosen
    exact chosen.map symm

theorem exact_MatrixAssembleRow : MatrixAssembleRow := by
  intro bound B α Γ input depth raw prior old term args R tape key table termRead argsRead
  have step : D B Γ (contextUpdate R (rawCons term args) input prior old) :=
    consOfGraph (matrixRoute (matrixTermCases bound)) matrixArgs term args tape termRead argsRead
  have oldRow := (exact_OpenContextMemoUpdate R (rawCons term args) input prior old table).mp step
  have selected : D B Γ (contextualRow R (rawCons term args) input (pairTerm depth raw)) :=
    headTransport (scratchRow (constantZero 2) R) (rawCons term args)
      (suc prior) (pairTerm depth raw) ![input,z] key oldRow
  exact (exact_OpenSelectedContextMemo R (rawCons term args) input depth raw).mpr selected

theorem exact_MatrixRowsAtPositiveKey : MatrixRowsAtPositiveKey := by
  intro bound B α Γ input depth raw lower goal positive use
  let R := singletonMatrixStage bound
  apply exact_MatrixPreviousTable R B α Γ input depth raw lower goal positive
  intro β j Δ p old keep key table
  let P := matrixRoute (matrixTermCases bound)
  let a := input.relabel j
  apply programCases P ![p,old,a,z] (goal.relabel j)
  intro γ k Θ term stay termGraph
  simp only [quadInputsRename,zRelabel] at termGraph
  apply programCases matrixArgs ![p.relabel k,old.relabel k,a.relabel k,z] ((goal.relabel j).relabel k)
  intro δ e Ω args retain argsGraph
  simp only [quadInputsRename,zRelabel] at argsGraph
  let m := e ∘ k
  let n := m ∘ j
  have across : ∀ f ∈ Δ, f.relabel m ∈ Ω := keptThrough stay retain
  have key' := renameInto key m Ω across
  simp only [eqnRelabel,sucRelabel,typedPairRename,Term.relabel_relabel] at key'
  have table' := renameInto table m Ω across
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel,Term.relabel_relabel] at table'
  have keepTerm := renameInto termGraph e Ω retain
  simp only [programRename,quadInputsRename,zRelabel,Term.relabel_relabel] at keepTerm
  have argsAt : D B Ω (programGraph matrixArgs args ![p.relabel m,old.relabel m,input.relabel n,z]) := by
    simpa only [m,n,a,Term.relabel_relabel,Function.comp_assoc] using argsGraph
  have termAt : D B Ω (programGraph P (term.relabel e) ![p.relabel m,old.relabel m,input.relabel n,z]) := by
    simpa only [m,n,a,Term.relabel_relabel,Function.comp_assoc] using keepTerm
  have packed := exact_MatrixAssembleRow bound B δ Ω (input.relabel n) (depth.relabel n)
    (raw.relabel n) (p.relabel m) (old.relabel m) (term.relabel e) args key' table' termAt argsAt
  have done := use δ n Ω (term.relabel e) args (keptThrough keep across) packed
  simpa only [m,n,formulaRelabelComposition,Function.comp_assoc] using done

theorem exact_MatrixLambdaInvert : MatrixLambdaInvert := by
  intro bound B α Γ input depth bind body output goal seen use
  let increased := suc depth
  let childKey := pairTerm increased body
  have rawCell := (exact_OpenRawConsBounds B α Γ increased body).1
  have positive : D B Γ (ltF z childKey) :=
    strictWeakTrans z increased childKey (zeroBelowSuccessor depth) rawCell
  apply exact_MatrixRowsAtPositiveKey bound B α Γ input increased body z goal positive
  intro β j Δ transformed args keep child
  simp only [increased,sucRelabel] at child
  have parent := renameInto seen j Δ keep
  simp only [programRename,tripleInputsRename,lambdaRename,sucRelabel] at parent
  have rebuilt := exact_MatrixLambdaIntro bound B β Δ (input.relabel j) (depth.relabel j)
    (bind.relabel j) (body.relabel j) transformed args child
  obtain ⟨same⟩ := valueUnique (singletonMatrixValue bound)
    (suc (output.relabel j)) (suc (lambdaTerm (bind.relabel j) transformed))
    ![input.relabel j,depth.relabel j,lambdaTerm (bind.relabel j) (body.relabel j)] parent rebuilt
  exact use β j Δ transformed args keep child ⟨cancelSuc same⟩

#print axioms exact_MatrixPreviousTable
#print axioms exact_MatrixAssembleRow
#print axioms exact_MatrixRowsAtPositiveKey
#print axioms exact_MatrixLambdaInvert

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
