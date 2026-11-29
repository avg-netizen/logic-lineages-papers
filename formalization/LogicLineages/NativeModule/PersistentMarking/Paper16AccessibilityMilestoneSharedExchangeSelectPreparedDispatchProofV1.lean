module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! The mapped sparse witness dispatch uses explicit object programs. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)

open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc eqnRelabel zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)

open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)

open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)

open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)

open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)

open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)

open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV2

open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupProofV1 (exact_OpenPreparedSelectMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1 (moveSelectTapeShape)

open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1 (SelectTapeShape)

open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)

open SourceComputabilityFormulaSupportProof (numeral)

open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1 (exact_OpenSelectPreparedRetape)

attribute [local irreducible] programGraph rawSelectFlag rawSelectPrefixTerm

theorem selectWitnessRename {α β : Type} (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) :=
  Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1.selectWitnessRename p j

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem renameWindow (Q : Program 3) (ctx ty q : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (held : D B Γ (windowAt Q ctx ty q)) :
    D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j) (q.relabel j)) := by
  change D B Γ (windowGraph Q ctx ty q) at held
  change D B Δ (windowGraph Q (ctx.relabel j) (ty.relabel j) (q.relabel j))
  simpa only [windowRename] using renameInto held j Δ keep

set_option maxHeartbeats 240000 in
theorem exact_OpenSelectPreparedDispatch : OpenSelectPreparedDispatch := by
  intro K Q Wrapped B pointwise M domains τ α Γ
    input depth targetCtx ty q payload r left right f ann label bs es flag index types code picked tail extra
    listed shape typeEq owner domainEq dstShape flagOK srcParse srcDrop srcLookup srcMember matrixLeft matrixRight leftQ rightQ
  let q₀ := labelOutput f ann (suc label) bs es
  let r₀ := rawSelectPrefixTerm f label bs es τ picked domains
  let goal := programGraph Wrapped (suc z) ![targetCtx,ty,left,rootWitnessTerm payload,right]
  have src := exchangeImageColumnTape true M input depth q q₀ left shape.numbered matrixLeft
  have dst := exchangeImageColumnTape true M input depth r r₀ right dstShape matrixRight
  refine exact_OpenPreparedSelectMatrixReplay M domains τ B α Γ input depth index picked f ann label bs es
    code tail left right extra goal src dst srcParse srcDrop srcLookup srcMember ?_
  intro β j Δ mappedBs mappedEs decoded suffix image keep eqL eqR atImage
  have moved := moveSelectTapeShape q payload f ann label bs es flag index types extra j Δ keep shape
  have retained : D B Δ (bit rawSelectFlag ![q.relabel j,payload.relabel j,r.relabel j]) := by
    simpa only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto flagOK j Δ keep
  have restored : G B Δ Wrapped (suc z)
      ![targetCtx.relabel j,ty.relabel j,left.relabel j,rootWitnessTerm (payload.relabel j),right.relabel j] := by
    refine exact_OpenSelectPreparedRetape K Q Wrapped B pointwise M domains τ β Δ
      (input.relabel j) (depth.relabel j) (targetCtx.relabel j) (ty.relabel j) (q.relabel j)
      (payload.relabel j) (r.relabel j) (left.relabel j) (right.relabel j) (f.relabel j) (ann.relabel j)
      (label.relabel j) mappedBs mappedEs (flag.relabel j) (index.relabel j) (types.relabel j) (picked.relabel j)
      decoded suffix image extra listed moved.flagValue moved.payloadFields ?_ ?_ ?_ eqR eqL retained atImage
      (renameWindow Q targetCtx ty left j Δ keep leftQ) (renameWindow Q targetCtx ty right j Δ keep rightQ)
    · simpa only [eqnRelabel,numeralRename] using renameInto typeEq j Δ keep
    · simpa only [eqnRelabel,numeralRename] using renameInto owner j Δ keep
    · simpa only [eqnRelabel,numeralRename] using renameInto domainEq j Δ keep
  simpa only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel,selectWitnessRename] using restored

#print axioms selectWitnessRename
#print axioms exact_OpenSelectPreparedDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1
