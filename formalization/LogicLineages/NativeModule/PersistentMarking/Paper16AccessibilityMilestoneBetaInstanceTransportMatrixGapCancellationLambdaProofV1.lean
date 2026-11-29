module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLambdaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLambdaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm addSucc congSuc)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixValueFromRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesProofV1 (exact_MatrixLambdaIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixLambdaInvert)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
  (exact_MatrixTermRowAtPositiveKey exact_MatrixSuccessorKeyPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1 (gapBoundsRename exact_GapBoundsUnderBinder)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationScopeProofV1
  (exact_CancellationEarlierRaw exact_CancellationAtRawUse cancellationBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLambdaTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem smallerBody (dom child : OTerm α) : D B Γ (ltF child (lambdaTerm dom child)) := by
  let ending := rawCons child z
  let fields := rawCons dom ending
  have first := (exact_OpenRawConsBounds B α Γ child z).1
  have next := (exact_OpenRawConsBounds B α Γ dom ending).2
  have root := (exact_OpenRawConsBounds B α Γ (numeral 2) fields).2
  exact strictTrans child fields (lambdaTerm dom child) (strictTrans child ending fields first next) root

private theorem moveInputs (P : Program 3) (out : OTerm α) (xs ys : Fin 3 → OTerm α)
    (same : ∀ i, D B Γ (eqn (xs i) (ys i))) (ran : D B Γ (programGraph P out xs)) :
    D B Γ (programGraph P out ys) := by
  unfold programGraph at ran ⊢
  apply graphInputTransport B α 3 Γ _ out xs ys _ ran
  intro i
  rw [onEquality]
  exact same i

private theorem assemble (H : Program 2)
    (dom arg depth raised expected hi lo : OTerm α)
    (hiEq : D B Γ (eqn raised (lambdaTerm dom hi)))
    (loEq : D B Γ (eqn expected (lambdaTerm dom lo)))
    (child : D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc lo) ![arg,suc depth,hi])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected) ![arg,depth,raised]) := by
  let K := boundInstance H
  let P := singletonMatrixValue K
  let goal := programGraph P (suc expected) ![arg,depth,raised]
  apply exact_MatrixTermRowAtPositiveKey K B α Γ arg (suc depth) hi lo goal
    (exact_MatrixSuccessorKeyPositive depth hi) child
  intro β j Δ args keep row
  simp only [sucRelabel] at row
  let d := dom.relabel j
  let a := arg.relabel j
  let n := depth.relabel j
  let l := lo.relabel j
  let h := hi.relabel j
  let q := raised.relabel j
  let r := expected.relabel j
  have left : D B Δ (eqn q (lambdaTerm d h)) := by
    simpa only [eqnRelabel,lambdaRename] using renameInto hiEq j Δ keep
  have right : D B Δ (eqn r (lambdaTerm d l)) := by
    simpa only [eqnRelabel,lambdaRename] using renameInto loEq j Δ keep
  have rebuilt := exact_MatrixLambdaIntro K B β Δ a n d h l args row
  have inputs : ∀ i : Fin 3, D B Δ (eqn ((![a,n,lambdaTerm d h] : Fin 3 → OTerm β) i)
      ((![a,n,q] : Fin 3 → OTerm β) i)) := by
    intro i
    exact Fin.cases ⟨refl a⟩ (Fin.cases ⟨refl n⟩ (Fin.cases (left.map symm) (fun x => Fin.elim0 x))) i
  have carried := moveInputs P (suc (lambdaTerm d l)) ![a,n,lambdaTerm d h] ![a,n,q] inputs rebuilt
  have returned := outputTransport P (suc (lambdaTerm d l)) (suc r) ![a,n,q]
    (right.map (fun eq => congSuc (symm eq))) carried
  simpa only [goal,programRename,tripleInputsRename,sucRelabel] using returned

private theorem onRows (H : Program 2)
    (dom raw arg amount cutoff position raised expected hi highArgs lo lowArgs : OTerm α)
    (earlier : D B Γ (cancellationBelowRaw H (lambdaTerm dom raw)))
    (ranges : D B Γ (gapBounds amount cutoff position))
    (hiEq : D B Γ (eqn raised (lambdaTerm dom hi)))
    (loEq : D B Γ (eqn expected (lambdaTerm dom lo)))
    (highRow : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage matrixShiftBound))
      (rawCons hi highArgs) ![suc amount,suc cutoff,raw]))
    (lowRow : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage matrixShiftBound))
      (rawCons lo lowArgs) ![amount,suc cutoff,raw])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected)
      ![arg,position,raised]) := by
  let depth := position
  let depthBelow := suc position
  let P := singletonMatrixValue (boundInstance H)
  have small := exact_CancellationEarlierRaw H (lambdaTerm dom raw) raw (smallerBody dom raw) earlier
  obtain ⟨clauses⟩ := exact_CancellationAtRawUse H raw arg amount (suc cutoff) (suc position) hi lo small
  obtain ⟨hiGraph⟩ := exact_MatrixValueFromRow matrixShiftBound B α Γ (suc amount) (suc cutoff)
    raw hi highArgs highRow
  obtain ⟨loGraph⟩ := exact_MatrixValueFromRow matrixShiftBound B α Γ amount (suc cutoff)
    raw lo lowArgs lowRow
  obtain ⟨belowRange⟩ := exact_GapBoundsUnderBinder amount cutoff position ranges
  have child : D B Γ (programGraph P (suc lo) ![arg,depthBelow,hi]) :=
    ⟨Derivation.implicationElimination (Derivation.conjunctionLeft clauses)
      (Derivation.conjunctionIntroduction belowRange (Derivation.conjunctionIntroduction hiGraph loGraph))⟩
  have inputs : ∀ i : Fin 3, D B Γ (eqn ((![arg,depthBelow,hi] : Fin 3 → OTerm α) i)
      ((![arg,suc depth,hi] : Fin 3 → OTerm α) i)) := by
    intro i
    exact Fin.cases ⟨refl arg⟩ (Fin.cases ⟨refl (suc position)⟩
      (Fin.cases ⟨refl hi⟩ (fun x => Fin.elim0 x))) i
  exact assemble H dom arg depth raised expected hi lo hiEq loEq
    (moveInputs P (suc lo) ![arg,depthBelow,hi] ![arg,suc depth,hi] inputs child)

private theorem cancellationGraph (H : Program 2) (dom raw arg amount cutoff position raised expected : OTerm α)
    (earlier : D B Γ (cancellationBelowRaw H (lambdaTerm dom raw)))
    (ranges : D B Γ (gapBounds amount cutoff position))
    (big : D B Γ (programGraph matrixShiftValue (suc raised) ![suc amount,cutoff,lambdaTerm dom raw]))
    (small : D B Γ (programGraph matrixShiftValue (suc expected) ![amount,cutoff,lambdaTerm dom raw])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected)
      ![arg,position,raised]) := by
  let goal := programGraph (singletonMatrixValue (boundInstance H)) (suc expected)
    ![arg,position,raised]
  apply exact_MatrixLambdaInvert matrixShiftBound B α Γ (suc amount) cutoff dom raw raised goal big
  intro β j Δ hi hiArgs keep highRow hiEq
  simp only [sucRelabel] at highRow
  have small' := renameInto small j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,lambdaRename] at small'
  have ranges' := renameInto ranges j Δ keep
  rw [gapBoundsRename] at ranges'
  have earlier' := renameInto earlier j Δ keep
  simp only [cancellationBelowRawRename,lambdaRename] at earlier'
  apply exact_MatrixLambdaInvert matrixShiftBound B β Δ (amount.relabel j) (cutoff.relabel j)
    (dom.relabel j) (raw.relabel j) (expected.relabel j) (goal.relabel j) small'
  intro γ k Ω lo loArgs stay lowRow loEq
  have h := renameInto highRow k Ω stay
  simp only [programRename,tripleInputsRename,sucRelabel,rawConsRename] at h
  have e := renameInto hiEq k Ω stay
  simp only [eqnRelabel,lambdaRename] at e
  have prev := renameInto earlier' k Ω stay
  simp only [cancellationBelowRawRename,lambdaRename] at prev
  have rangesHere := renameInto ranges' k Ω stay
  rw [gapBoundsRename] at rangesHere
  have report := onRows H ((dom.relabel j).relabel k) ((raw.relabel j).relabel k)
    ((arg.relabel j).relabel k) ((amount.relabel j).relabel k) ((cutoff.relabel j).relabel k)
    ((position.relabel j).relabel k)
    ((raised.relabel j).relabel k) ((expected.relabel j).relabel k)
    (hi.relabel k) (hiArgs.relabel k) lo loArgs prev rangesHere e loEq h lowRow
  simpa only [goal,programRename,tripleInputsRename,sucRelabel,addRelabel] using report

theorem exact_MatrixGapCancellationLambda : MatrixGapCancellationLambda := by
  intro H B α Γ dom raw arg amount cutoff position raised expected ih
  apply Nonempty.map Derivation.implicationIntroduction
  let premise := gapBounds amount cutoff position ⊓
    (programGraph matrixShiftValue (suc raised) ![suc amount,cutoff,lambdaTerm dom raw] ⊓
      programGraph matrixShiftValue (suc expected) ![amount,cutoff,lambdaTerm dom raw])
  have both : Derivation B (premise :: Γ) premise := Derivation.hypothesis List.mem_cons_self
  exact cancellationGraph H dom raw arg amount cutoff position raised expected
    (ih.map (fun d => addHyp d premise)) ⟨Derivation.conjunctionLeft both⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight both)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight both)⟩

#print axioms exact_MatrixGapCancellationLambda

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLambdaProofV1
