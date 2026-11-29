module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (projectionValue successorValue outputTransport headTransport compositionValue programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc addSucc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalEqualityTestSubtractionProof (diagonal)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalRawListRecursion (lookup)
open ID1Completion.InternalRawListRecursionSyntaxProof (lookupGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey packedKey binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalLiteralTypedContextMemoProof
  (contextualTable selectedContextMemo exact_OpenContextMemoLookup exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixStageKeys : MatrixStageKeys := by
  intro B α Γ prior old input depth raw tape key
  have numeric : D B Γ (programGraph currentKey (suc prior) tape) :=
    unaryGraph .succ (.projection 0) (suc prior) prior tape (successorValue ![prior])
      (projectionValue 0 tape)
  have keyed := outputTransport currentKey (suc prior) (pairTerm depth raw) tape key numeric
  have encoded : D B Γ (programGraph packedKey (rawCons depth raw) tape) :=
    unaryGraph .succ currentKey (rawCons depth raw) (pairTerm depth raw) tape
      (successorValue ![pairTerm depth raw]) keyed
  obtain ⟨fields⟩ := canonicalCell (body := B) (Γ := Γ) depth raw
  exact ⟨unaryGraph cellHead packedKey depth (rawCons depth raw) tape
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight fields)⟩ encoded,
    unaryGraph cellTail packedKey raw (rawCons depth raw) tape
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight fields)⟩ encoded⟩

private theorem atActualOffset (R depthProgram rawProgram : Program 4)
    (prior old input depth raw lag value : OTerm α)
    (table : D B Γ (contextualTable R old input prior))
    (offset : D B Γ (eqn (OrdinaryArithmetic.addTerm (pairTerm depth raw) lag) prior))
    (hasDepth : D B Γ (programGraph depthProgram depth ![prior,old,input,z]))
    (hasRaw : D B Γ (programGraph rawProgram raw ![prior,old,input,z])) :
    (D B Γ (programGraph (matrixChildRow depthProgram rawProgram) value ![prior,old,input,z]) ↔
      D B Γ (programGraph (selectedContextMemo R) value ![input,depth,raw])) := by
  let xs : Fin 4 → OTerm α := ![prior,old,input,z]
  let key := pairTerm depth raw
  let total := OrdinaryArithmetic.addTerm key lag
  let compute := matrixChildKey depthProgram rawProgram
  let delay := matrixChildOffset compute
  let inputs : Fin 2 → Program 4 := Fin.cons delay (Fin.cons (.projection 1) Fin.elim0)
  have observedKey : D B Γ (programGraph compute key xs) :=
    binaryGraph pair depthProgram rawProgram key depth raw xs (pairGraph depth raw) hasDepth hasRaw
  have difference : D B Γ (programGraph subtract lag ![key,prior]) := by
    have exactSub : D B Γ (programGraph subtract lag (Fin.cons key (Fin.cons total Fin.elim0))) :=
      diagonal key lag
    have tapes : (Fin.cons key (Fin.cons total Fin.elim0) : Fin 2 → OTerm α) = ![key,total] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i
    rw [tapes] at exactSub
    unfold programGraph at exactSub ⊢
    apply graphInputTransport B α 2 Γ (OrdinaryArithmetic.graphFormula subtract)
      lag ![key,total] ![key,prior] _ exactSub
    intro i
    rw [onEquality]
    exact Fin.cases (⟨refl key⟩ : D B Γ (eqn key key)) (Fin.cases offset (fun e => Fin.elim0 e)) i
  have observedOffset : D B Γ (programGraph delay lag xs) :=
    binaryGraph subtract compute (.projection 0) lag key prior xs difference observedKey
      (projectionValue 0 xs)
  have computed : ∀ i, D B Γ (programGraph (inputs i) ((![lag,old] : Fin 2 → OTerm α) i) xs) :=
    fun i => Fin.cases observedOffset (Fin.cases (projectionValue 1 xs) (fun e => Fin.elim0 e)) i
  have tableAt : D B Γ (contextualTable R old input total) :=
    headTransport (scratchTable (constantZero 2) R) old prior total ![input,z] (offset.map symm) table
  have lookupValue := exact_OpenContextMemoLookup R value input key lag old tableAt
  have select := exact_OpenSelectedContextMemo (B := B) (Γ := Γ) R value input depth raw
  constructor
  · intro report
    have pulled : D B Γ (lookupGraph value lag old) :=
      compositionRecover lookup inputs value xs ![lag,old] report computed
    exact select.mpr (lookupValue.mp pulled)
  · intro report
    exact compositionValue lookup inputs value xs ![lag,old] (lookupValue.mpr (select.mp report)) computed

theorem exact_MatrixEarlierLookup : MatrixEarlierLookup := by
  intro R depthProgram rawProgram B α Γ prior old input depth raw value tape table earlier hasDepth hasRaw
  let P := matrixChildRow depthProgram rawProgram
  let Left := programGraph P value tape
  let Right := programGraph (selectedContextMemo R) value ![input,depth,raw]
  have usingOffset (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (D B Δ (Left.relabel j) ↔ D B Δ (Right.relabel j)) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply orderCases Γ (pairTerm depth raw) (suc prior) goal earlier
    intro β j Δ lag keep offset
    simp only [typedPairRename,sucRelabel] at offset
    have keptTable := renameInto table j Δ keep
    simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at keptTable
    have keptDepth := renameInto hasDepth j Δ keep
    simp only [tape,programRename,quadInputsRename,zRelabel] at keptDepth
    have keptRaw := renameInto hasRaw j Δ keep
    simp only [tape,programRename,quadInputsRename,zRelabel] at keptRaw
    let key := pairTerm (depth.relabel j) (raw.relabel j)
    obtain ⟨shifted⟩ := offset
    have shift : D B Δ (eqn (OrdinaryArithmetic.addTerm key lag) (prior.relabel j)) :=
      ⟨cancelSuc (trans (symm (addSucc key lag)) shifted)⟩
    have actual := atActualOffset R depthProgram rawProgram (prior.relabel j) (old.relabel j)
      (input.relabel j) (depth.relabel j) (raw.relabel j) lag (value.relabel j) keptTable shift
      keptDepth keptRaw
    exact use β j Δ keep (by
      simpa only [Left,Right,tape,programRename,quadInputsRename,tripleInputsRename,zRelabel] using actual)
  exact ⟨fun report => usingOffset Right (fun β j Δ keep actual => actual.mp (renameInto report j Δ keep)),
    fun report => usingOffset Left (fun β j Δ keep actual => actual.mpr (renameInto report j Δ keep))⟩

theorem exact_MatrixValueFromRow : MatrixValueFromRow := by
  intro bound B α Γ input depth raw value arguments selected
  let xs : Fin 3 → OTerm α := ![input,depth,raw]
  let R := singletonMatrixStage bound
  let head : Program 3 := .composition cellHead (fun _ : Fin 1 => selectedContextMemo R)
  obtain ⟨read⟩ := canonicalCell (body := B) (Γ := Γ) value arguments
  have first : D B Γ (programGraph head value xs) := by
    apply compositionValue cellHead (fun _ : Fin 1 => selectedContextMemo R) value xs
      ![rawCons value arguments] ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight read)⟩
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected
  apply compositionValue .succ (fun _ : Fin 1 => head) (suc value) xs ![value] (successorValue ![value])
  intro i
  obtain rfl := Fin.eq_zero i
  exact first

#print axioms exact_MatrixStageKeys
#print axioms exact_MatrixEarlierLookup
#print axioms exact_MatrixValueFromRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
