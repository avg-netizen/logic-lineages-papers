module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverFittedMemoStepSelectionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalStrictAuxWindowTargets

/-! Coherent-base successor of the previously checked finite-front proof.
The original object-term conclusion uses the actual coherent window. Target
hashes and the source mapping are recorded in
`verification/codex-after-fable-2026-11-28/RAW-CALIBRATION-SOURCE-MAP.md`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename projectionValue successorValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter currentKey)
open NumberedWindowInternalAuxMeasureStepTargets (shapeCheck)
open NumberedWindowInternalAuxWindowOpenTargets (contextStep windowGraph)
open NumberedWindowInternalCoverFittedMemoStepSelectionProof (exact_OpenSelectedFittedStepCases)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePackedLeast (contextOption)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxPositive strictAuxUpdate strictAuxWindow)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1 (exact_OpenFiniteResultBase)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotTargetsV1
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafProofV1 (exact_OpenBoundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow variableWindowValue)

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1 (exact_OpenCoherentBase)

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def boundPrior (ty idx : OTerm α) : OTerm α :=
  pairTerm (numeral 1) (rawCons ty (rawCons idx z))

private theorem priorRename {β : Type} (ty idx : OTerm α) (j : α → β) :
    (boundPrior ty idx).relabel j = boundPrior (ty.relabel j) (idx.relabel j) := by
  simp only [boundPrior,pairTerm,addRelabel,mulRelabel,rawConsRename,zRelabel,numeralRename]

private theorem onInput (n : Nat) (p : Program 1) (i : Fin n) (out : OTerm α)
    (xs : Fin n → OTerm α) (held : D B Γ (unary p out (xs i))) :
    D B Γ (programGraph (.composition p (fun _ : Fin 1 => .projection i)) out xs) := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] held
  intro k
  obtain rfl := Fin.eq_zero k
  exact projectionValue i xs

private theorem baseAtStep (base : Program 2) (T : Program 1)
    (ctx prior result old : OTerm α)
    (noAux : D B Γ (unary termShape z (suc prior)))
    (step : D B Γ (contextStep (strictAuxUpdate base T) (suc result) prior old ctx)) :
    D B Γ (programGraph base (suc result) ![ctx,suc prior]) := by
  let tape : Fin 4 → OTerm α := ![prior,old,ctx,z]
  have key : D B Γ (programGraph currentKey (suc prior) tape) :=
    unaryGraph .succ (.projection 0) (suc prior) prior tape
      (successorValue ![prior]) (projectionValue 0 tape)
  have rejected := unaryGraph termShape currentKey z (suc prior) tape noAux key
  have picked := zeroBranchElim shapeCheck (binaryAfter base (.projection 2) currentKey)
    (strictAuxPositive T) (suc result) tape rejected step
  apply compositionRecover base ![.projection 2,currentKey] (suc result) tape ![ctx,suc prior] picked
  intro i
  exact Fin.cases (projectionValue 2 tape) (Fin.cases key (fun k => Fin.elim0 k)) i

private theorem slotFromParsed (s : Settings) (inner lexical : Program 2) (T : Program 1)
    (ctx ty idx out parsed : OTerm α)
    (strict : D B Γ (windowGraph
      (strictAuxWindow (coherentBase (finiteResultBase s (variableFrontWindow T (boundFrontWindow T inner))) lexical) T)
      ctx out (namedTerm 1 ty idx)))
    (context : D B Γ (unary parser (suc parsed) ctx)) :
    D B Γ (programGraph slotCheck (suc z) ![idx,ctx,ty] ⊓ eqn out ty) := by
  let base := variableFrontWindow T (boundFrontWindow T inner)
  let goal := programGraph slotCheck (suc z) ![idx,ctx,ty] ⊓ eqn out ty
  apply exact_OpenSelectedFittedStepCases (coherentBase (finiteResultBase s base) lexical) T (boundPrior ty idx) ctx out goal strict
  intro β j Δ old keep step
  simp only [goal,conjunctionRename,programRename,sucRelabel,zRelabel,tripleInputsRename,eqnRelabel]
  simp only [priorRename] at step
  let c := ctx.relabel j
  let t := ty.relabel j
  let i := idx.relabel j
  let o := out.relabel j
  let raw := namedTerm 1 t i
  have noAux : D B Δ (unary termShape z raw) :=
    exact_OpenLiteralOtherTag 6 1 4 [t,i] (by decide)
  have guardedCoherent := baseAtStep (coherentBase (finiteResultBase s base) lexical) T c
    (boundPrior t i) o old noAux step
  have guarded := ((exact_OpenCoherentBase (finiteResultBase s base) lexical B β Δ c raw o).mp
    guardedCoherent).1
  have chosen := ((exact_OpenFiniteResultBase s base B β Δ c raw o).mp guarded).1
  let xs : Fin 2 → OTerm β := ![c,raw]
  have noFree : D B Δ (unary (header 0 2) z raw) :=
    exact_OpenLiteralOtherTag 0 1 2 [t,i] (by decide)
  have hit := zeroBranchElim (onRaw (header 0 2)) (boundFrontWindow T inner)
    (variableWindowValue T) (suc o) xs (onInput 2 (header 0 2) 1 z xs noFree) chosen
  have actualCtx := renameInto context j Δ keep
  simp only [unaryRename,sucRelabel] at actualCtx
  obtain ⟨_,⟨slot⟩,⟨same⟩⟩ :=
    (exact_OpenBoundFrontWindow T inner B β Δ c t i (parsed.relabel j) o actualCtx).mp hit
  exact ⟨Derivation.conjunctionIntroduction slot same⟩

theorem exact_CoherentJoinedBoundSlot : CoherentJoinedBoundSlot := by
  intro s inner lexical T V TV baseM B α Γ ctx ty idx out Tg base Q held
  let C := measuredStrictCover V TV baseM
  let raw := namedTerm 1 ty idx
  let W := strictAuxWindow base Tg
  let goal := programGraph slotCheck (suc z) ![idx,ctx,ty] ⊓ eqn out ty
  have sealed := ((exact_OpenJoinedAuxiliaryWindow s base Tg V TV baseM ctx out raw).mp held).1
  obtain ⟨strict,cover⟩ := (exact_OpenSealedWindow C s W ctx out raw).1 sealed
  have possible : D B Γ goal := by
    apply optionGraphCases parser ![ctx] goal
    · intro β j Δ keep zero
      rw [unaryInputsRename] at zero
      have present := renameInto cover j Δ keep
      simp only [coverageReport,programRename,sucRelabel,zRelabel,tripleInputsRename] at present
      let xs : Fin 3 → OTerm β := ![ctx.relabel j,z,raw.relabel j]
      obtain ⟨checks⟩ := conjunctionRecover contextPresent (ownSeed C s) xs present
      have absent : D B Δ (programGraph contextOption z xs) := onInput 3 parser 0 z xs zero
      have rejected := zeroBranchElim contextOption (constantZero 3) (constantOne 3)
        (suc z) xs absent ⟨Derivation.conjunctionLeft checks⟩
      obtain ⟨bad⟩ := valueUnique (constantZero 3) (suc z) z xs rejected (constantZeroValue xs)
      exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
    · intro β j Δ parsed keep found
      rw [unaryInputsRename] at found
      have baseRun := renameInto strict j Δ keep
      simp only [windowRename,raw,namedRename] at baseRun
      simp only [goal,conjunctionRename,programRename,sucRelabel,zRelabel,tripleInputsRename,eqnRelabel]
      exact slotFromParsed s inner lexical Tg (ctx.relabel j) (ty.relabel j) (idx.relabel j)
        (out.relabel j) parsed baseRun found
  obtain ⟨both⟩ := possible
  exact ⟨⟨Derivation.conjunctionLeft both⟩,⟨Derivation.conjunctionRight both⟩⟩

#print axioms exact_CoherentJoinedBoundSlot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotProofV1
