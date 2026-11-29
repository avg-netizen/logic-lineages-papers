module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSuccessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue programRename headTransport recursionZeroValue successorValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (addZero symm trans)
open ID1Completion.InternalMultiplicationLawsProof (congMulLeft mulZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorZero)
open ID1Completion.InternalListCodec (consCode headCode)
open ID1Completion.InternalListCodecSupportProof (consDestruction)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalSparseDecode (leftCandidate rightCandidate)
open NumberedWindowInternalSparseDecodeSuccessProof (pairToSuccess)
open NumberedWindowInternalSparseFieldCell (atPredecessor cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchBase scratchStep scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalLiteralTypedContextMemoProof
  (contextualRow contextualTable selectedContextMemo exact_OpenSelectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixInitialRow : MatrixInitialRow := by
  intro R B α Γ input
  let C := constantZero 2
  apply programCases consCode ![z,z] _
  intro β j Δ tab _ cons
  simp only [binaryInputsRename,zRelabel] at cons
  simp only [contextualRow,programRename,tripleInputsRename,zRelabel]
  let params : Fin 2 → OTerm β := ![input.relabel j,z]
  have start : D B Δ (programGraph (scratchBase C) tab params) := by
    apply compositionValue consCode ![C,constantZero 2] tab params ![z,z] cons
    intro i
    exact Fin.cases (zeroConstantValue params)
      (Fin.cases (zeroConstantValue params) (fun k => Fin.elim0 k)) i
  have table : D B Δ (contextualTable R tab (input.relabel j) z) :=
    recursionZeroValue (scratchBase C) (scratchStep R) tab params start
  obtain ⟨parts⟩ := consDestruction tab z z cons
  apply compositionValue headCode (fun _ : Fin 1 => scratchTable C R)
    z ![z,input.relabel j,z] ![tab] ⟨Derivation.conjunctionLeft parts⟩
  intro i
  obtain rfl := Fin.eq_zero i
  exact table

private theorem atZero (p : Program 1) (has : D B Γ (unary p z (pairTerm z z))) :
    D B Γ (unary (atPredecessor p) (z : OTerm α) z) := by
  let s : OTerm α := OrdinaryArithmetic.addTerm z z
  have pz : Derivation B Γ (eqn (pairTerm z z) z) :=
    trans (addZero (OrdinaryArithmetic.mulTerm s s))
      (trans (congMulLeft s (addZero z)) (mulZero s))
  have zero : D B Γ (unary p z z) :=
    headTransport p z (pairTerm z z) z Fin.elim0 ⟨pz⟩ has
  apply compositionValue p (fun _ : Fin 1 => predecessor) z ![z] ![z] zero
  intro i
  obtain rfl := Fin.eq_zero i
  exact predecessorZero

theorem exact_MatrixZeroKeyValues : MatrixZeroKeyValues := by
  intro bound B α Γ input depth raw key
  let R := singletonMatrixStage bound
  let step := selectedContextMemo R
  let P : Program 3 := .composition cellHead (fun _ : Fin 1 => step)
  let tape : Fin 3 → OTerm α := ![input,depth,raw]
  have remembered := exact_MatrixInitialRow R B α Γ input
  have touched : D B Γ (contextualRow R z input (pairTerm depth raw)) :=
    headTransport (scratchRow (constantZero 2) R) z z (pairTerm depth raw) ![input,z]
      (key.map symm) remembered
  have selected : D B Γ (programGraph step z tape) :=
    (exact_OpenSelectedContextMemo R z input depth raw).mpr touched
  obtain ⟨zero⟩ := pairToSuccess (pairTerm (z : OTerm α) z) z z (pairGraph z z)
  have head : D B Γ (unary cellHead z z) :=
    atZero leftCandidate ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight zero)⟩
  have tail : D B Γ (unary cellTail z z) :=
    atZero rightCandidate ⟨Derivation.conjunctionRight (Derivation.conjunctionRight zero)⟩
  have before : D B Γ (programGraph P z tape) := by
    apply compositionValue cellHead (fun _ : Fin 1 => step) z tape ![z] head
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected
  constructor
  · apply compositionValue .succ (fun _ : Fin 1 => P) (suc z) tape ![z] (successorValue ![z])
    intro i
    obtain rfl := Fin.eq_zero i
    exact before
  · apply compositionValue cellTail (fun _ : Fin 1 => step) z tape ![z] tail
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected

#print axioms exact_MatrixInitialRow
#print axioms exact_MatrixZeroKeyValues

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyProofV1
