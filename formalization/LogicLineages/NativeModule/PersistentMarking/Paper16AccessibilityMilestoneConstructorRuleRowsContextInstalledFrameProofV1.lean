module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextInstalledFrameTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFallbackDecoderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxFirstTickSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBoundedFallbackOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFallbackOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextInstalledFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue compositionValue valueUnique headTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAtomicFallbackDecoderProof (exact_OpenAtomicFallbackUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicFallback)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxFirstTickSupportProof (shapeReject)
open NumberedWindowInternalLiteralAuxRootLeafFieldsProof (sourceParts)
open NumberedWindowInternalLiteralBoundedFallback (fallback admitted clip)
open NumberedWindowInternalLiteralBoundedFallbackOpenProof (clipSuccess)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFallbackOpenProof (exact_OpenClippedLambdaFallbackCall exact_OpenLambdaFallbackCall)
open NumberedWindowInternalLiteralLambdaFrameOpenPartsProof (LambdaParts)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback lambdaHeadTest lambdaWitnessTest otherLambdaCases chosenLambdaFrame)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw chosenFrame)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick (tagFiveTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (completeContextFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextInstalledFrameTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther headTest)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem contradictHead (h k : Nat) (different : h ≠ k) (q : OTerm α) (fields : List (OTerm α))
    (head : D B Γ (unary cellHead (numeral h) q))
    (packed : D B Γ (eqn q (rawCons (numeral k) (packedBody fields)))) : D B Γ (⊥ : Formula α) := by
  let raw := rawCons (numeral k) (packedBody fields)
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral k) (packedBody fields)
  obtain ⟨moved⟩ := packed
  have other := headTransport cellHead (numeral k) raw q Fin.elim0 ⟨symm moved⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  obtain ⟨bad⟩ := valueUnique cellHead (numeral h) (numeral k) ![q] head other
  exact ⟨numeralNeApply h k different bad⟩

private theorem notAuxiliary (h : Nat) (different : h ≠ 6) (q w r : OTerm α)
    (head : D B Γ (unary cellHead (numeral h) q)) : D B Γ (programGraph sourceIsAux z ![q,w,r]) := by
  let F := bit sourceIsAux (![q,w,r] : Fin 3 → OTerm α)
  have no : D B (F :: Γ) (⊥ : Formula α) := by
    apply sourceParts q w r ⊥ ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ d c f a keep same _
    have lit := renameInto head j Δ (fun p h => keep p (List.mem_cons_of_mem _ h))
    simp only [unaryRename,numeralRename] at lit
    exact contradictHead h 6 different (q.relabel j) [d,c,f,a] lit same
  obtain ⟨no⟩ := no
  exact shapeReject (literal 1 6) 4 0 ![q,w,r] ⟨Derivation.implicationIntroduction no⟩

private theorem headTestZero (h k : Nat) (different : h ≠ k) (q w r : OTerm α)
    (head : D B Γ (unary cellHead (numeral h) q)) : D B Γ (programGraph (headTest k) z ![q,w,r]) := by
  let gate : Program 1 := .composition equalityTest ![cellHead,literal 1 k]
  have bad : D B Γ ((eqn (numeral h : OTerm α) (numeral k)).not) :=
    ⟨Derivation.implicationIntroduction (numeralNeApply h k different (Derivation.hypothesis List.mem_cons_self))⟩
  have localTest : D B Γ (unary gate z q) := by
    apply compositionValue equalityTest ![cellHead,literal 1 k] z ![q] ![numeral h,numeral k]
      (equalityReject (numeral h) (numeral k) bad)
    intro i
    exact Fin.cases head (Fin.cases (literalGraph k ![q]) (fun j => Fin.elim0 j)) i
  exact onTape gate 0 z ![q,w,r] localTest

private theorem onlyConstructorContext (h : Nat) (valid : h = 4 ∨ h = 5) (q w r n : OTerm α)
    (head : D B Γ (unary cellHead (numeral h) q))
    (computed : D B Γ (programGraph (lambdaFallback (headOther completeContextFrames)) (suc n) ![q,w,r])) :
    D B Γ (programGraph completeContextFrames (suc n) ![q,w,r]) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let L := bit lambdaWitnessTest xs
  let goal := programGraph completeContextFrames (suc n) xs
  obtain ⟨report⟩ := computed
  have lambda : D B (L :: Γ) goal := by
    apply exact_OpenLambdaFallbackCall (headOther completeContextFrames) q w r n goal
      ⟨Derivation.hypothesis List.mem_cons_self⟩ ⟨addHyp report L⟩
    intro β j Δ d a child e b keep fields _
    have heads := renameInto head j Δ (fun p h => keep p (List.mem_cons_of_mem _ h))
    simp only [unaryRename,numeralRename] at heads
    obtain ⟨bad⟩ := contradictHead h 2 (by omega) (q.relabel j) [d,a] heads fields.source
    exact ⟨Derivation.explosion bad⟩
  have argument : D B (L.not :: Γ) goal := by
    have tagZero : D B (L.not :: Γ) (programGraph lambdaWitnessTest z xs) :=
      shapeReject (literal 1 1) 1 1 xs ⟨Derivation.hypothesis List.mem_cons_self⟩
    have held := zeroBranchElim lambdaWitnessTest (otherLambdaCases (headOther completeContextFrames))
      chosenLambdaFrame (suc n) xs tagZero ⟨addHyp report L.not⟩
    have lifted : D B (L.not :: Γ) (unary cellHead (numeral h) q) := head.map (fun d => addHyp d L.not)
    have trans := zeroBranchElim lambdaHeadTest (headOther completeContextFrames) (constantZero 3)
      (suc n) xs (headTestZero h 2 (by omega) q w r lifted) held
    exact zeroBranchElim (headTest 1) completeContextFrames (constantZero 3)
      (suc n) xs (headTestZero h 1 (by omega) q w r lifted) trans
  exact ⟨disjunctionElimination (excludedMiddle L)
    (Derivation.implicationIntroduction (Classical.choice lambda))
    (Derivation.implicationIntroduction (Classical.choice argument))⟩

theorem exact_OpenInstalledConstructorFrame : OpenInstalledConstructorFrame := by
  intro B α Γ h q w r n valid head callback
  let F := fallback (lambdaFallback (headOther completeContextFrames))
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have stripped := zeroBranchElim sourceIsAux (atomicFallback F) (branch tagFiveTest (constantZero 3) chosenFrame)
    (suc n) xs (notAuxiliary h (by omega) q w r head) callback
  have clipped := exact_OpenAtomicFallbackUnderlying F q w r n stripped
  have chosen := exact_OpenClippedLambdaFallbackCall (headOther completeContextFrames) q w r n clipped
  have graph : D B Γ (programGraph clip (suc n) ![suc n,w]) := by
    apply compositionRecover clip ![lambdaFallback (headOther completeContextFrames),.projection 1]
      (suc n) xs ![suc n,w] clipped
    intro i
    exact Fin.cases chosen (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) i
  exact ⟨onlyConstructorContext h valid q w r n head chosen,clipSuccess (suc n) w n graph⟩

#print axioms exact_OpenInstalledConstructorFrame

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextInstalledFrameProofV1
