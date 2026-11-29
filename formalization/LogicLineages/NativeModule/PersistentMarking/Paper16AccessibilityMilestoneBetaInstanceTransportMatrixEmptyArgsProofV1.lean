module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue programRename headTransport recursionZeroValue zeroSuccessorCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (addZero symm trans)
open ID1Completion.InternalMultiplicationLawsProof (congMulLeft mulZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorZero predecessorSuccessor)
open ID1Completion.InternalListCodec (consCode headCode)
open ID1Completion.InternalListCodecSupportProof (consDestruction)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseDecode (rightCandidate)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldParser (scratchBase scratchStep scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename quadInputsRename)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralTypedContextMemoProof
  (contextualRow contextualTable selectedContextMemo exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixEarlierLookup)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsProofV1 (exact_MatrixArgsAtEmptyTape)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixAssembleRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem tailAtZero : D B Γ (unary cellTail (z : OTerm α) z) := by
  let p : OTerm α := pairTerm z z
  let s : OTerm α := OrdinaryArithmetic.addTerm z z
  have pz : Derivation B Γ (eqn p z) :=
    trans (addZero (OrdinaryArithmetic.mulTerm s s))
      (trans (congMulLeft s (addZero z)) (mulZero s))
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (z : OTerm α) z
  have tail : D B Γ (unary cellTail z (suc p)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  have reduced : D B Γ (unary rightCandidate z p) := by
    apply compositionRecover rightCandidate (fun _ : Fin 1 => predecessor)
      z ![suc p] ![p] tail
    intro i
    obtain rfl := Fin.eq_zero i
    exact predecessorSuccessor p
  have zero : D B Γ (unary rightCandidate z z) :=
    headTransport rightCandidate z p z Fin.elim0 ⟨pz⟩ reduced
  apply compositionValue rightCandidate (fun _ : Fin 1 => predecessor) z ![z] ![z] zero
  intro i
  obtain rfl := Fin.eq_zero i
  exact predecessorZero

private theorem zeroKeyRow (R : Program 4) (input : OTerm α) :
    D B Γ (contextualRow R z input z) := by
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

private theorem observedFrom (bound : Program 3) (arg depth raw row out : OTerm α)
    (read : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound)) row ![arg,depth,raw]))
    (tail : D B Γ (unary cellTail out row)) :
    D B Γ (programGraph (matrixArgumentValue bound) out ![arg,depth,raw]) := by
  apply compositionValue cellTail (fun _ : Fin 1 => selectedContextMemo (singletonMatrixStage bound))
    out ![arg,depth,raw] ![row] tail
  intro i
  obtain rfl := Fin.eq_zero i
  exact read

private theorem nilAtPositiveKey (bound : Program 3) (arg depth prior old : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm depth z)))
    (table : D B Γ (contextualTable (singletonMatrixStage bound) old arg prior)) :
    D B Γ (programGraph (matrixArgumentValue bound) z ![arg,depth,z]) := by
  let R := singletonMatrixStage bound
  let P := matrixRoute (matrixTermCases bound)
  have nilRead := exact_MatrixArgsAtEmptyTape B α Γ prior old arg depth key
  apply programCases P ![prior,old,arg,z] _
  intro β j Δ term keep report
  simp only [programRename,tripleInputsRename,zRelabel]
  simp only [quadInputsRename,zRelabel] at report
  have key' := renameInto key j Δ keep
  simp only [eqnRelabel,typedPairRename,sucRelabel,zRelabel] at key'
  have tab := renameInto table j Δ keep
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at tab
  have nil := renameInto nilRead j Δ keep
  simp only [programRename,quadInputsRename,zRelabel] at nil
  have row := exact_MatrixAssembleRow bound B β Δ (arg.relabel j) (depth.relabel j) z
    (prior.relabel j) (old.relabel j) term z key' tab report nil
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) term z
  exact observedFrom bound (arg.relabel j) (depth.relabel j) z (rawCons term z) z row
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩

set_option maxHeartbeats 450000 in
theorem exact_MatrixEmptyArgumentValue : MatrixEmptyArgumentValue := by
  intro bound B α Γ arg depth
  let R := singletonMatrixStage bound
  let P := eqn (pairTerm depth z) z
  let goal := programGraph (matrixArgumentValue bound) z ![arg,depth,z]
  apply zeroSuccessorCases Γ (pairTerm depth z) goal
  · have starts : D B (P :: Γ) (contextualRow R z arg z) := zeroKeyRow R arg
    have equal : D B (P :: Γ) (eqn z (pairTerm depth z)) :=
      ⟨symm (Derivation.hypothesis List.mem_cons_self)⟩
    have row : D B (P :: Γ) (contextualRow R z arg (pairTerm depth z)) :=
      headTransport (scratchRow (constantZero 2) R) z z (pairTerm depth z) ![arg,z] equal starts
    exact observedFrom bound arg depth z z z
      ((exact_OpenSelectedContextMemo R z arg depth z).mpr row) tailAtZero
  · intro β j Δ prior _ key
    simp only [typedPairRename,zRelabel] at key
    apply programCases (scratchTable (constantZero 2) R) ![prior,arg.relabel j,z] (goal.relabel j)
    intro γ k Θ old keep table
    simp only [tripleInputsRename,zRelabel] at table
    have key' := renameInto key k Θ keep
    simp only [eqnRelabel,typedPairRename,sucRelabel,zRelabel] at key'
    have symmetric : D B Θ (eqn (suc (prior.relabel k)) (pairTerm ((depth.relabel j).relabel k) z)) :=
      key'.map symm
    simpa only [goal,programRename,tripleInputsRename,zRelabel] using
      nilAtPositiveKey bound ((arg.relabel j).relabel k) ((depth.relabel j).relabel k)
        (prior.relabel k) old symmetric table

theorem exact_MatrixEarlierArgumentValue : MatrixEarlierArgumentValue := by
  intro bound dp rp B α Γ prior old input depth raw out R tape table lower depthAt rawAt observed
  dsimp only [tape] at depthAt rawAt ⊢
  let step := selectedContextMemo R
  apply programCases step ![input,depth,raw] _
  intro β j Δ row keep selected
  simp only [tripleInputsRename] at selected
  simp only [programRename,quadInputsRename,zRelabel]
  let p := prior.relabel j
  let h := old.relabel j
  let a := input.relabel j
  let d := depth.relabel j
  let r := raw.relabel j
  let u := out.relabel j
  let xs : Fin 4 → OTerm β := ![p,h,a,z]
  have seen := renameInto observed j Δ keep
  simp only [programRename,tripleInputsRename] at seen
  have t := renameInto table j Δ keep
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at t
  have dRead := renameInto depthAt j Δ keep
  simp only [programRename,quadInputsRename,zRelabel] at dRead
  have rRead := renameInto rawAt j Δ keep
  simp only [programRename,quadInputsRename,zRelabel] at rRead
  have earlier := renameInto lower j Δ keep
  simp only [ID1Completion.InternalOriginalOrderSyntaxProof.orderRename,typedPairRename,sucRelabel] at earlier
  have tail : D B Δ (unary cellTail u row) := by
    apply compositionRecover cellTail (fun _ : Fin 1 => step) u ![a,d,r] ![row] seen
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected
  have previous := (exact_MatrixEarlierLookup R dp rp B β Δ p h a d r row
    t earlier dRead rRead).mpr selected
  exact unaryGraph cellTail (matrixChildRow dp rp) u row xs tail previous

#print axioms exact_MatrixEmptyArgumentValue
#print axioms exact_MatrixEarlierArgumentValue

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
