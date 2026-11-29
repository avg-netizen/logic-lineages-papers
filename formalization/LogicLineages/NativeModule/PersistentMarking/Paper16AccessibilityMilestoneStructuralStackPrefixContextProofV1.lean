module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof

/-! The same actual prefix tape preserves an arbitrary relation on its tails.
Frozen target SHA-256 `fac75caa171367b96de4406c1eee32046b38271cdeb64e676ed172cc568f7bc4`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue)
open ID1Completion.InternalNumericIterationProof (frontSuccBackward)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1 (prefixState prefixStep)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1 (readPrefixState exact_PrefixStepPush)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1

attribute [local irreducible] programGraph

theorem exact_PrefixContextRows : PrefixContextRows := by
  intro R B α Γ input depth src dst state read
  let tape : Fin 4 → OTerm α := ![input,depth,src,dst]
  let callbacks : Fin 2 → Program 4 := ![.projection 0,prefixState]
  have inputs (i : Fin 2) : G B Γ (callbacks i) ((![input,state] : Fin 2 → OTerm α) i) tape :=
    Fin.cases (projectionValue 0 tape) (Fin.cases read (fun j => Fin.elim0 j)) i
  exact ⟨fun h => compositionRecover R callbacks (suc z) tape ![input,state] h inputs,
    fun h => compositionValue R callbacks (suc z) tape ![input,state] h inputs⟩

theorem exact_PrefixContextInit : PrefixContextInit := by
  intro R B α Γ input src dst tail
  let state := rawCons src dst
  have read := (readPrefixState (B := B) (Γ := Γ) input z src dst state).mpr (repeatZeroValue prefixStep state)
  exact (exact_PrefixContextRows R B α Γ input z src dst state read).mpr tail

theorem exact_PrefixContextPush : PrefixContextPush := by
  intro R B α Γ input depth src dst dom checked
  let goal := matrixContextAt (prefixContext R) input (suc depth) (rawCons dom src) (rawCons dom dst)
  apply programCases prefixState ![input,depth,src,dst] goal
  intro β j Δ state keep read
  simp only [quadInputsRename] at read
  have previous := renameInto checked j Δ keep
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at previous
  let a := input.relabel j
  let d := depth.relabel j
  let s := src.relabel j
  let t := dst.relabel j
  let x := dom.relabel j
  have oldTail := (exact_PrefixContextRows R B β Δ a d s t state read).mp previous
  have oldRepeat := (readPrefixState a d s t state).mp read
  have pushed := frontSuccBackward prefixStep d state (rawCons (rawCons x s) (rawCons x t))
    (rawCons s t) (exact_PrefixStepPush B β Δ x s t) oldRepeat
  have current := (readPrefixState a (suc d) (rawCons x s) (rawCons x t) state).mpr pushed
  simp only [goal,matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel,rawConsRename]
  exact (exact_PrefixContextRows R B β Δ a (suc d) (rawCons x s) (rawCons x t) state current).mpr oldTail

#print axioms exact_PrefixContextRows
#print axioms exact_PrefixContextInit
#print axioms exact_PrefixContextPush

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextProofV1
