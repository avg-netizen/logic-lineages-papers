module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! Frozen e7a2171d. Only the actual selected child path, original concrete
scan witness and original installed pair fuel appear in the final gate. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
  (addressCapTerm insertionCapTerm directCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenProofV1
  (exact_OpenStatDirectFuelReport exact_OpenStatDirectCertificateWithinFuel)
open Paper16AccessibilityMilestoneCommonTupleStatEndpointCapProofV1 (exact_OpenStatPairFuelReport)
open Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1 (exact_OpenInsertedListRawCap)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel statTypeCap)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1 (addressLimitRename rowLimitRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCutProofV1 (exact_OpenStatDCoreFromScans)
open Paper16AccessibilityMilestoneWrappedJoinedStatFinishTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatGateProofV1 (exact_OpenStatMultisetEarlier)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1 (insertCases)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)} {Δ : List (Formula β)}

private theorem moveUnary (p : Program 1) (o x : OTerm α) (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (read : D B Γ (unary p o x)) : D B Δ (unary p (o.relabel j) (x.relabel j)) := by
  simpa only [unaryRename] using renameInto read j Δ keep

private theorem moveRepack (raw code : OTerm α) (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (read : D B Γ (repackGraph raw code)) : D B Δ (repackGraph (raw.relabel j) (code.relabel j)) := by
  simp only [repackGraph] at read ⊢
  simpa only [programRename,ID1Completion.InternalRecursionGraphStepSyntaxProof.consTermRename,
    ID1Completion.InternalControlGraphSupportProof.emptyRename] using renameInto read j Δ keep

private theorem movePermutations (s t k r a left right : OTerm α)
    (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (p : StatMappedPermutations B Γ s t k r a left right) :
    StatMappedPermutations B Δ (s.relabel j) (t.relabel j) (k.relabel j) (r.relabel j)
      (a.relabel j) (left.relabel j) (right.relabel j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto p.sourcePermutation j Δ keep
  · simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto p.targetPermutation j Δ keep
  · simpa only [appendRename] using renameInto p.sourceAppend j Δ keep
  · simpa only [appendRename] using renameInto p.targetAppend j Δ keep

set_option maxHeartbeats 1100000 in
theorem exact_OpenStatFinishMultiset : OpenStatFinishMultiset := by
  intro C path s K i coordinate B α Γ ctx ty a b cap W F keys rows source target kept removed
    mappedSource mappedTarget sortedSource sortedTarget keptKeys removedKeys addedKeys leftKeys rightKeys
    added count head tail T x y capRun budget srcRead dstRead permutations sortA sortB typedA typedB
    sourcePack targetPack keptPack removedPack cell countRun countBound keptBound removedBound built
  let direct := dCore i path permutation
  let pairProgram := statPairFuel C s K
  let goal := Accepted (multisetEarlier direct coordinate pairProgram) y x
  let rowCap := insertionCapTerm cap ctx T F
  apply insertCases path added addedKeys removed rowCap goal built
  intro β j Δ rowScratch inserted chosenCount repeatBound keep data
  let ctx' := ctx.relabel j
  let ty' := ty.relabel j
  let cap' := cap.relabel j
  let F' := F.relabel j
  let keys' := keys.relabel j
  let rows' := rows.relabel j
  let T' : OTerm β := numeral (statTypeCap K)
  let rowCap' := insertionCapTerm cap' ctx' T' F'
  let source' := source.relabel j
  let target' := target.relabel j
  let x' := addressTerm ctx' ty' (a.relabel j)
  let y' := addressTerm ctx' ty' (b.relabel j)
  let k := kept.relabel j
  let d := removed.relabel j
  let cert := tripleTerm 5 k d inserted
  let fuel := suc (directCapTerm keys' rows')
  have capGraph := renameInto capRun j Δ keep
  simp only [programRename,binaryInputsRename,x,y,addressRename] at capGraph
  have Fgraph := moveUnary _ F cap j keep budget.path
  have keyGraph := renameInto budget.keyBound j Δ keep
  simp only [programRename,binaryInputsRename,addressLimitRename,T,numeralRename] at keyGraph
  have rowGraph := renameInto budget.rowBound j Δ keep
  simp only [programRename,binaryInputsRename,rowLimitRename,T,numeralRename] at rowGraph
  have inside : D B Δ (Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2.StatInsertListData path
      (added.relabel j) (addedKeys.relabel j) d rowCap' rowScratch inserted chosenCount repeatBound) := by
    simpa only [rowCap,rowCap',d,rowLimitRename,T,T',numeralRename,cap',ctx',F'] using data
  have observed : D B Δ (unary poolLength chosenCount (added.relabel j)) :=
    andL (andR (andR (andR inside)))
  have oldCount := moveUnary poolLength count added j keep countRun
  obtain ⟨countEq⟩ := valueUnique poolLength (count.relabel j) chosenCount ![added.relabel j] oldCount observed
  have countOK := renameInto countBound j Δ keep
  simp only [orderRename,sucRelabel] at countOK
  obtain ⟨cnt⟩ := countOK
  have insertedCap := exact_OpenInsertedListRawCap path B β Δ (added.relabel j) (addedKeys.relabel j) d rowCap'
    rowScratch inserted chosenCount repeatBound cap' rows' inside ⟨orderLeft (suc cap') countEq cnt⟩ rowGraph
  have kit := renameInto keptBound j Δ keep
  have rod := renameInto removedBound j Δ keep
  simp only [orderRename,sucRelabel] at kit rod
  have report := exact_OpenStatDirectFuelReport B β Δ cap' ctx' T' F' keys' rows' Fgraph keyGraph rowGraph
  have checked := exact_OpenStatDirectCertificateWithinFuel B β Δ cap' ctx' T' F' keys' rows' fuel k d inserted
    Fgraph keyGraph rowGraph report kit rod insertedCap
  have trace := exact_OpenStatPairFuelReport C s K B β Δ ctx' ty' (a.relabel j) (b.relabel j) cap' fuel capGraph report
  have remCell := renameInto cell j Δ keep
  rw [consGraphRename] at remCell
  have accepted := exact_OpenStatDCoreFromScans i path B β Δ source' target' k d inserted
    (mappedSource.relabel j) (mappedTarget.relabel j) (sortedSource.relabel j) (sortedTarget.relabel j)
    (keptKeys.relabel j) (removedKeys.relabel j) (addedKeys.relabel j) (leftKeys.relabel j) (rightKeys.relabel j)
    (added.relabel j) rowCap' rowScratch chosenCount repeatBound (head.relabel j) (tail.relabel j)
    (movePermutations _ _ _ _ _ _ _ j keep permutations)
    (moveUnary sort _ _ j keep sortA) (moveUnary sort _ _ j keep sortB)
    (by simpa only [sucRelabel,zRelabel] using moveUnary (typedScratch i) _ _ j keep typedA)
    (by simpa only [sucRelabel,zRelabel] using moveUnary (typedScratch i) _ _ j keep typedB)
    (moveRepack _ _ j keep sourcePack) (moveRepack _ _ j keep targetPack)
    (moveRepack _ _ j keep keptPack) (moveRepack _ _ j keep removedPack) remCell inside
  have spend := exact_OpenStatMultisetEarlier direct coordinate pairProgram B β Δ x' y' source' target' fuel cert
    (by simpa only [x',x,ctx',ty',addressRename] using moveUnary coordinate source x j keep srcRead)
    (by simpa only [y',y,ctx',ty',addressRename] using moveUnary coordinate target y j keep dstRead)
    trace accepted checked
  simpa only [goal,Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,x,y,x',y',ctx',ty',addressRename] using spend

#print axioms exact_OpenStatFinishMultiset

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishProofV1
